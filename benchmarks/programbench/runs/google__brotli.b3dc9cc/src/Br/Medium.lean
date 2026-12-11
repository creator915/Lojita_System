import Br.Types
import Br.DictData
import Br.EncodeCommand
import Br.EncodeLZ
import Std.Data.HashMap.Basic
namespace Br.Medium
open Br.Types Br.EncodeCommand

-- A bounded two-candidate dictionary search for the non-optimal parser.
-- Separate fast (4..7 byte) candidates from longer stems. Materialize only
-- offsets and ranks; do not allocate a transformed string per input offset.
private structure Entry where
  start : Nat
  size : Nat
  id : Nat
  words : Nat
  rank : Nat
  deriving Inhabited

private structure Bucket where
  long : Option Entry := none
  short : Option Entry := none
  deriving Inhabited

private abbrev Index := Std.HashMap Nat Bucket

-- The medium-quality hash has two slots per 14-bit prefix: one short
-- stem and one long stem. The bitset describes preferred RFC dictionary
-- stems in RFC group order, not compressed text. We inferred the
-- collision decisions by compressing shuffled, delimited dictionary
-- words and reading their public command distances. Unknown slots use
-- the deterministic rank below.
private def preferred : Array Nat :=
  ("5bf40108677f793dece08d201f97f196d1fcdbb75b95720bcf37cb5573733961b9db001cf6cdf3def33add8f5cbefd7ebee638dc9ffecbaffccf737fedfae7b7aff73efb7efb6fff5fbf77f97eff3bfeef37fffeffff7ef73bb36bfbed1ffbbffdfdc9ffdfe7fffffffffbd7effffabefbf63d4ddbda83ddb3ff7f12e4dc2f6ffff7fbcff9dfdf9cf58f3d33ebabd54ee3dc67e37e6bd697efdbcfcffbdf6fb67c557e3af3d1f3487eb1ff3de59fefeabaf6cec7f37bfe65fd794675671f1560ffe7fd7862fbff89f2aeee35efe3be1236aca87dfe35071cffdbe5b7ebeeceef5ac0b9bee01957ed469dcf1573c2e9741ce814f396aa45ee5b07d736ba7e6b9376fdffc77feba9e9fb9d9bcbf5966dfea762fbb87beee56ab76274fded6a783fffedb65effb1df7cdff309f1bc1c51a5eba5853be05d11eb771bf8faf1d55efbad23918baebdba4eecbfb80f727effe3ff77d5d85f3ff9fd1ff5b9fe739befe3efe2fddaaf48c9fdfbacbaffff7cd65b7fad6ff77afff75e5e1ee31d9aab8774bfe7927df27dfceef6fba5ef8afad575daddff80e72eef93dffafb8fac5ebfaf7f04db4bf2fd45d76f57b95f7cc773e9e5ccffb7cf3f0bdfecd5df77deddf3bc9bc53f03fb0fbcecfc7f3db709aa57e3c340822208761ff1709dfa3c2ffe0468fbdffbffdb38d51409291496b801262360f8bb9ff0b139ef396266f9795941af55fe6fff6b6bf5be31a39ebffea1d0ef8ba23dceffdd19337f4312b4438fe4fe27d9656af0575342f871b2bbdb57e2c04feb03e55b1e5c3a2cbf72cbb5533a45149842635f855d519321d26e49b42c40ca1d086a28a25a00e35f3fdef7c5882d1278f79db075eb5bb02959712ab7bb6bf507b1c66e6834deaa3b1f53728644410cc42d528a54a72486859e7bbb9c04f30bda021d4e77031c708fb786b8816db18cc534f69d008e507c2128971e25db16b4612bb0fe94469c100e2b0014668e70a0482e944ae14887c09416608867291021bd914518921c845e8ac30fe997bab36540ad094c175e1b2639c659504248185aeb2beebe21d0c8a0ee6d0c08039805eff69fffef6fd9e3bde95b8bef2fa15d799d68ed9326ee9a61f7c37f73b176fc1afb4c1393f9776ca4036638efc7d660dced658628e2651a7d2594c6e29e67ffc7e6fff5feee56e5b895c4755c62a3eb97aa20ef43db19c3a0dfd7cf9af720d57def268f63448d28a9927007387c101055538060617e59faef7fbedfd1fbf7bea67ef0b9735fd9f4c7d130dffd955243f391a9da6142302b8656b0d0d25a0a25331e095970ae0b202c0367fa00d2844022a3237a287866db184a1633821c75100f48d4c4239178084905328112a32fba68288481359980968968600602633f0850a1261abfbfffdfe3e0b7ae80688888c5426100807400001020260000443400ced9e4013cfa271cef340dec3adf70bac977ad16b054598b98fa288b9842b4eb1628561f24e21141aaa046a9138eb5060f2452001006d7da65033113508e8dce811ed9c06426001084ca412010603c62a2c437682900410c702caa08b08c97619501cf409421001088aaa02bb812784b00d5072945804302b6a00cea54014012fbc33cd7e9aa451dd1a3249497506007d0842011b27d5676308590b00864202498b8875621830100f0006020092420a05030100700138004030a18082449c0012040428a18018a0210c08100214a34048104802a2080460b102a00222000120004024802ca0c0184204001408810080030010a84044200040140286c1090aa007cbbf802b8d32c106a42d89e20510b032902c078a41c61214189c80a946d6040620d02134811c4400052080000001038110c402480a1002000c000000000604020f00105824090240700000061008914054ff22001081ea00001a18ab0b8550004820430400000000005200000000000100000000000008410400009428000035cc05918a62285005400c8043178025d12000904103415680100040005100a000500244242404044000810200014084001080000001000600004000820405032d1459fda82c1a100c181b0045990270c2429020001880002102484180820600402000490948080418220480010002002004000408008300082411040000000201850031a9c400840410400000000c0000c240081010000001400102000000000fab6925191b0aa2120004008000910001480f4021b062072922008b01220c1001b6188484200102100213881240000245020920c030440108000011000000400b14a1088100002982000c40400001a24d81a0610060c308200484000010a1d200c1a01408b0000001a9a0a62aa167a52ffdff365dff30000" : String).toList.toArray.map fun c =>
    if c <= '9' then c.toNat-'0'.toNat else c.toNat-'a'.toNat+10

private def key4 (s : Octets) (p : Nat) : Nat :=
  let v := s[p]!.toUInt32 ||| (s[p+1]!.toUInt32 <<< 8) |||
    (s[p+2]!.toUInt32 <<< 16) ||| (s[p+3]!.toUInt32 <<< 24)
  ((v * 506832829) >>> 18).toNat

private def better (e : Entry) (old : Option Entry) :=
  match old with
  | none => some e
  | some b => if e.rank < b.rank then some e else old

private def build (data : Octets) : Index := Id.run do
  let depths : Array Nat := #[10,10,11,11,10,10,10,10,10,9,9,8,7,7,8,7,7,6,6,5,5]
  let mut table : Index := {}
  let mut off := 0
  let mut ordinal := 0
  for j in [:depths.size] do
    let k := j+4
    let words := 1 <<< depths[j]!
    for i in [:words] do
      let key := key4 data off
      let picked := (preferred[ordinal/4]! >>> (ordinal%4)) % 2 == 1
      let rank := if picked then 0 else (i + 24) * (if k == 4 then 17 else if k <= 7 then 9 else
        if k <= 12 then 9 else k-2)
      let e : Entry := ⟨off,k,i,words,rank⟩
      let b := table.getD key {}
      table := table.insert key (if k < 8 then {b with short := better e b.short}
                                 else {b with long := better e b.long})
      off := off+k
      ordinal := ordinal+1
  return table

private def index := build Br.DictData.bytes

private def evaluate (e : Entry) (src : Octets) (pos stop beginDistance : Nat) :
    Option (Nat × Command) := Id.run do
  if e.size > src.size-pos then return none
  let mut n := 0
  for i in [:min e.size (stop-pos)] do
    if src[pos+i]! != Br.DictData.bytes[e.start+i]! then break
    n := n+1
  let delta := e.size-n
  if n < 4 || delta > 9 then return none
  let transform := (#[0,12,27,23,42,63,56,48,59,64] : Array Nat)[delta]!
  let d := beginDistance + e.id + e.words*transform + 1
  let saving := 135*n - 30*d.log2
  if saving <= 100 then return none
  return some (saving, {insertLen := 0, copyLen := n, distance := d, wordLen := some e.size})

private def matchAt (quality : Nat) (src : Octets) (pos stop b : Nat) :
    Option Command := do
  if stop < pos+4 then none else
    let bucket ← index[key4 src pos]?
    let a := bucket.long.bind (evaluate · src pos stop b)
    let c := if quality >= 5 then bucket.short.bind (evaluate · src pos stop b) else none
    match a,c with
    | some x,some y => some (if x.1 >= y.1 then x.2 else y.2)
    | some x,none | none,some x => some x.2
    | _,_ => none

/-- Dictionary alternative to a failed in-window LZ lookup. -/
def finder (quality lgwin dictBytes : Nat) (src : Octets) : Br.EncodeLZ.WordFinder :=
  fun pos remaining best => do
    if best > 0 then none else
      let b := dictBytes + min ((1 <<< lgwin) - 16) pos
      let m ← matchAt quality src pos (pos+remaining) b
      return ⟨m.copyLen,m.wordLen.getD m.copyLen,m.distance-b-1⟩

end Br.Medium

