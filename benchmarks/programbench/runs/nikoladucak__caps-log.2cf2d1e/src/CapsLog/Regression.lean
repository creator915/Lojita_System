import CapsLog.Types
import CapsLog.Calendar
import CapsLog.LogIndex
import CapsLog.Options
import CapsLog.Aes
import CapsLog.Annual
import CapsLog.Screen
import CapsLog.Runner
namespace CapsLog.Regression
open CapsLog.Types

def dates : Bool :=
  let fmt := "d%y_%m_%d.md"
  Calendar.formatDate fmt ⟨2024,2,29⟩ == "d24_02_29.md" &&
  Calendar.parseDate fmt "d24_02_29.md" == some ⟨2024,2,29⟩ &&
  (Calendar.parseDate fmt "d23_02_29.md").isNone &&
  (Calendar.parseDate fmt "d24_02_29.md.bak").isNone &&
  Calendar.parseDate "%Y%j" "2000060" == some ⟨2000,2,29⟩

def aesKat : Bool :=
  let key := (List.range 32).map Nat.toUInt8
  let msg := (List.range 16).map (fun n => (n * 17).toUInt8)
  Aes.block256 key msg == some [0x8e,0xa2,0xb7,0xca,0x51,0x67,0x45,0xbf,
                                 0xea,0xfc,0x49,0x90,0x4b,0x49,0x60,0x89]

def journal : Bool := Id.run do
  let ini := "log-dir-path=first\n[calendar-events.holidays.0]\nname=Leap Day\ndate=29.02.\n"
  let .ok base := Options.parseIni ini {} | return false
  let .ok c := Options.parseArgs ["--log-dir-path=second"] base | return false
  let d : Date := ⟨2024,2,29⟩
  let v : View := {today := d, cursor := d}
  let entry : Entry := ⟨d, "d24_02_29.md", "# Date\n* Outside\n# Work\n* Test (extra): body\n"⟩
  let xs := [entry]
  let idx := LogIndex.model c xs v
  let picked := LogIndex.model c xs {v with sectionIndex := 2}
  let (tomorrow, _) := Screen.handle c xs [] v "right"
  let (_, editAction) := Screen.handle c xs [] v "enter"
  let pic := Runner.stripCSI (Annual.render c xs v 144 40)
  return c.logDir == "second" && c.events.head?.any (fun e => e.groupName == "holidays") &&
    idx.sectionItems == [.all, .root, .named "Work"] && picked.tagItems == [none,some "Test"] &&
    tomorrow.cursor == ⟨2024,3,1⟩ && editAction == .editDay && pic.contains "Leap Day" &&
    pic.contains "Log preview for 29. 02. 24."

def passed := dates && aesKat && journal

end CapsLog.Regression
