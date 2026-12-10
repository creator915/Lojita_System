import Tuc.RegexTables
namespace Tuc.RegexScripts
open Tuc.RegexTables

-- Script and Script_Extensions are distinct: extensions can overlap.
-- Reuse a table where both properties contain exactly the same scalars.
private def s0 : ByteArray :=
  String.toUTF8 ("AekAAelMAelQAelaAeleAelg")

private def s1 : ByteArray :=
  String.toUTF8 ("AAYfAAYgAAZAAAZBACBPACBQAC5BAC5CAekAAelMAelQAelaAeleAelg")

private def s2 : ByteArray :=
  String.toUTF8 ("AQUwAQVkAQVvAQVw")

private def s3 : ByteArray :=
  String.toUTF8 ("AAMEAAMFAAMxAAMyAANeAANfAQUwAQVkAQVvAQVw")

private def s4 : ByteArray :=
  String.toUTF8 ("ARcAARcbARcdARcsARcwARdH")

private def s5 : ByteArray :=
  String.toUTF8 ("AAYAAAYFAAYGAAYMAAYNAAYbAAYcAAYfAAYgAAZAAAZBAAZLAAZWAAZwAAZxAAbdAAbeAAcAAAdQAAeAAAhwAAiPAAiQAAiSAAiXAAjiAAjjAAkAAPtQAPvDAPvTAP0+AP1AAP2QAP2SAP3IAP3PAP3QAP3wAP4AAP5wAP51AP52AP79AQ5gAQ5/AQ7CAQ7FAQ78AQ8AAe4AAe4E" ++
    "Ae4FAe4gAe4hAe4jAe4kAe4lAe4nAe4oAe4pAe4zAe40Ae44Ae45Ae46Ae47Ae48Ae5CAe5DAe5HAe5IAe5JAe5KAe5LAe5MAe5NAe5QAe5RAe5TAe5UAe5VAe5XAe5YAe5ZAe5aAe5bAe5cAe5dAe5eAe5fAe5gAe5hAe5jAe5kAe5lAe5nAe5rAe5sAe5zAe50Ae54Ae55Ae59" ++
    "Ae5+Ae5/Ae6AAe6KAe6LAe6cAe6hAe6kAe6lAe6qAe6rAe68Ae7wAe7y")

private def s6 : ByteArray :=
  String.toUTF8 ("AAYAAAYFAAYGAAbdAAbeAAcAAAdQAAeAAAhwAAiPAAiQAAiSAAiXAAjiAAjjAAkAACBPACBQAC5BAC5CAPtQAPvDAPvTAP2QAP2SAP3IAP3PAP3QAP3wAP4AAP5wAP51AP52AP79AQLgAQL8AQ5gAQ5/AQ7CAQ7FAQ78AQ8AAe4AAe4EAe4FAe4gAe4hAe4jAe4kAe4lAe4nAe4o" ++
    "Ae4pAe4zAe40Ae44Ae45Ae46Ae47Ae48Ae5CAe5DAe5HAe5IAe5JAe5KAe5LAe5MAe5NAe5QAe5RAe5TAe5UAe5VAe5XAe5YAe5ZAe5aAe5bAe5cAe5dAe5eAe5fAe5gAe5hAe5jAe5kAe5lAe5nAe5rAe5sAe5zAe50Ae54Ae55Ae59Ae5+Ae5/Ae6AAe6KAe6LAe6cAe6hAe6k" ++
    "Ae6lAe6qAe6rAe68Ae7wAe7y")

private def s7 : ByteArray :=
  String.toUTF8 ("AQhAAQhWAQhXAQhg")

private def s8 : ByteArray :=
  String.toUTF8 ("AAUxAAVXAAVZAAWLAAWNAAWQAPsTAPsY")

private def s9 : ByteArray :=
  String.toUTF8 ("AAMIAAMJAAUxAAVXAAVZAAWLAAWNAAWQAPsTAPsY")

private def s10 : ByteArray :=
  String.toUTF8 ("AQsAAQs2AQs5AQtA")

private def s11 : ByteArray :=
  String.toUTF8 ("AAC3AAC4AC4wAC4yAQsAAQs2AQs5AQtA")

private def s12 : ByteArray :=
  String.toUTF8 ("ABsAABtNABtOABuA")

private def s13 : ByteArray :=
  String.toUTF8 ("AKagAKb4AWgAAWo5")

private def s14 : ByteArray :=
  String.toUTF8 ("AWrQAWruAWrwAWr2")

private def s15 : ByteArray :=
  String.toUTF8 ("ABvAABv0ABv8ABwA")

private def s16 : ByteArray :=
  String.toUTF8 ("AAmAAAmEAAmFAAmNAAmPAAmRAAmTAAmpAAmqAAmxAAmyAAmzAAm2AAm6AAm8AAnFAAnHAAnJAAnLAAnPAAnXAAnYAAncAAneAAnfAAnkAAnmAAn/")

private def s17 : ByteArray :=
  String.toUTF8 ("AAK8AAK9AAlRAAlTAAlkAAlmAAmAAAmEAAmFAAmNAAmPAAmRAAmTAAmpAAmqAAmxAAmyAAmzAAm2AAm6AAm8AAnFAAnHAAnJAAnLAAnPAAnXAAnYAAncAAneAAnfAAnkAAnmAAn/ABzQABzRABzSABzTABzVABzXABzYABzZABzhABziABzqABzrABztABzuABzyABzzABz1ABz4" ++
    "AKjxAKjy")

private def s18 : ByteArray :=
  String.toUTF8 ("ARwAARwJARwKARw3ARw4ARxGARxQARxt")

private def s19 : ByteArray :=
  String.toUTF8 ("AALqAALsADEFADEwADGgADHA")

private def s20 : ByteArray :=
  String.toUTF8 ("AALHAALIAALJAALMAALZAALaAALqAALsADABADAEADAIADASADATADAgADAqADAuADAwADAxADA3ADA4ADD7ADD8ADEFADEwADGgADHAAP5FAP5HAP9hAP9m")

private def s21 : ByteArray :=
  String.toUTF8 ("ARAAARBOARBSARB2ARB/ARCA")

private def s22 : ByteArray :=
  String.toUTF8 ("ACgAACkA")

private def s23 : ByteArray :=
  String.toUTF8 ("ABoAABocABoeABog")

private def s24 : ByteArray :=
  String.toUTF8 ("ABoAABocABoeABogAKnPAKnQ")

private def s25 : ByteArray :=
  String.toUTF8 ("ABdAABdU")

private def s26 : ByteArray :=
  String.toUTF8 ("ABc1ABc3ABdAABdU")

private def s27 : ByteArray :=
  String.toUTF8 ("AREAARE1ARE2ARFI")

private def s28 : ByteArray :=
  String.toUTF8 ("AAnmAAnwABBAABBKAREAARE1ARE2ARFI")

private def s29 : ByteArray :=
  String.toUTF8 ("ABQAABaAABiwABj2ARqwARrA")

private def s30 : ByteArray :=
  String.toUTF8 ("AQKgAQLR")

private def s31 : ByteArray :=
  String.toUTF8 ("AAC3AAC4ACBaACBbACBdACBeAC4xAC4yAQKgAQLR")

private def s32 : ByteArray :=
  String.toUTF8 ("AKoAAKo3AKpAAKpOAKpQAKpaAKpcAKpg")

private def s33 : ByteArray :=
  String.toUTF8 ("ABOgABP2ABP4ABP+AKtwAKvA")

private def s34 : ByteArray :=
  String.toUTF8 ("AAMAAAMDAAMEAAMFAAMLAAMNAAMjAAMlAAMwAAMyABOgABP2ABP4ABP+AKtwAKvA")

private def s35 : ByteArray :=
  String.toUTF8 ("AQ+wAQ/M")

private def s36 : ByteArray :=
  String.toUTF8 ("AAPiAAPwACyAACz0ACz5AC0A")

private def s37 : ByteArray :=
  String.toUTF8 ("AAC3AAC4AAMAAAMBAAMEAAMGAAMHAAMIAAN0AAN2AAPiAAPwACyAACz0ACz5AC0AAC4XAC4YAQLgAQL8")

private def s38 : ByteArray :=
  String.toUTF8 ("AS+QAS/z")

private def s39 : ByteArray :=
  String.toUTF8 ("AQEAAQECAS+QAS/z")

private def s40 : ByteArray :=
  String.toUTF8 ("AQgAAQgGAQgIAQgJAQgKAQg2AQg3AQg5AQg8AQg9AQg/AQhA")

private def s41 : ByteArray :=
  String.toUTF8 ("AQEAAQEDAQEHAQE0AQE3AQFAAQgAAQgGAQgIAQgJAQgKAQg2AQg3AQg5AQg8AQg9AQg/AQhA")

private def s42 : ByteArray :=
  String.toUTF8 ("AAQAAASFAASHAAUwAByAAByLAB0rAB0sAB14AB15AC3gAC4AAKZAAKagAP4uAP4wAeAwAeBuAeCPAeCQ")

private def s43 : ByteArray :=
  String.toUTF8 ("AAK8AAK9AAMAAAMDAAMEAAMFAAMGAAMHAAMIAAMJAAMLAAMMAAMRAAMSAAQAAAUwAByAAByLAB0rAB0sAB14AB15AB34AB35AC3gAC4AAC5DAC5EAKZAAKagAP4uAP4wAeAwAeBuAeCPAeCQ")

private def s44 : ByteArray :=
  String.toUTF8 ("AAkAAAlRAAlVAAlkAAlmAAmAAKjgAKkAARsAARsK")

private def s45 : ByteArray :=
  String.toUTF8 ("AAK8AAK9AAkAAAlTAAlVAAmAABzQABz3ABz4ABz6ACDwACDxAKgwAKg6AKjgAKkAARsAARsK")

private def s46 : ByteArray :=
  String.toUTF8 ("ARkAARkHARkJARkKARkMARkUARkVARkXARkYARk2ARk3ARk5ARk7ARlHARlQARla")

private def s47 : ByteArray :=
  String.toUTF8 ("ARgAARg8")

private def s48 : ByteArray :=
  String.toUTF8 ("AAlkAAlwAKgwAKg6ARgAARg8")

private def s49 : ByteArray :=
  String.toUTF8 ("AQQAAQRQ")

private def s50 : ByteArray :=
  String.toUTF8 ("AbwAAbxrAbxwAbx9AbyAAbyJAbyQAbyaAbycAbyg")

private def s51 : ByteArray :=
  String.toUTF8 ("AAC3AAC4AAMHAAMJAAMKAAMLAAMjAAMlAC48AC49AbwAAbxrAbxwAbx9AbyAAbyJAbyQAbyaAbycAbyk")

private def s52 : ByteArray :=
  String.toUTF8 ("ATAAATRWATRgAUP7")

private def s53 : ByteArray :=
  String.toUTF8 ("AQUAAQUo")

private def s54 : ByteArray :=
  String.toUTF8 ("AAC3AAC4AAMFAAMGAQUAAQUo")

private def s55 : ByteArray :=
  String.toUTF8 ("AQ/gAQ/3")

private def s56 : ByteArray :=
  String.toUTF8 ("ABIAABJJABJKABJOABJQABJXABJYABJZABJaABJeABJgABKJABKKABKOABKQABKxABKyABK2ABK4ABK/ABLAABLBABLCABLGABLIABLXABLYABMRABMSABMWABMYABNbABNdABN9ABOAABOaAC2AAC2XAC2gAC2nAC2oAC2vAC2wAC23AC24AC2/AC3AAC3HAC3IAC3PAC3QAC3X" ++
    "AC3YAC3fAKsBAKsHAKsJAKsPAKsRAKsXAKsgAKsnAKsoAKsvAefgAefnAefoAefsAeftAefvAefwAef/")

private def s57 : ByteArray :=
  String.toUTF8 ("AAMOAAMPABIAABJJABJKABJOABJQABJXABJYABJZABJaABJeABJgABKJABKKABKOABKQABKxABKyABK2ABK4ABK/ABLAABLBABLCABLGABLIABLXABLYABMRABMSABMWABMYABNbABNdABN9ABOAABOaAC2AAC2XAC2gAC2nAC2oAC2vAC2wAC23AC24AC2/AC3AAC3HAC3IAC3P" ++
    "AC3QAC3XAC3YAC3fAKsBAKsHAKsJAKsPAKsRAKsXAKsgAKsnAKsoAKsvAefgAefnAefoAefsAeftAefvAefwAef/")

private def s58 : ByteArray :=
  String.toUTF8 ("AQ1AAQ1mAQ1pAQ2GAQ2OAQ2Q")

private def s59 : ByteArray :=
  String.toUTF8 ("AAYMAAYNAAYbAAYcAAYfAAYgAQ1AAQ1mAQ1pAQ2GAQ2OAQ2Q")

private def s60 : ByteArray :=
  String.toUTF8 ("ABCgABDGABDHABDIABDNABDOABDQABD7ABD8ABEAAByQABy7ABy9ABzAAC0AAC0mAC0nAC0oAC0tAC0u")

private def s61 : ByteArray :=
  String.toUTF8 ("AAC3AAC4AAWJAAWKABCgABDGABDHABDIABDNABDOABDQABEAAByQABy7ABy9ABzAACBaACBbAC0AAC0mAC0nAC0oAC0tAC0uAC4xAC4y")

private def s62 : ByteArray :=
  String.toUTF8 ("ACwAACxgAeAAAeAHAeAIAeAZAeAbAeAiAeAjAeAlAeAmAeAr")

private def s63 : ByteArray :=
  String.toUTF8 ("AAC3AAC4AAMDAAMEAAMFAAMGAASEAASFAASHAASIAAWJAAWKABD7ABD8ACBaACBbACwAACxgAC5DAC5EAKZvAKZwAeAAAeAHAeAIAeAZAeAbAeAiAeAjAeAlAeAmAeAr")

private def s64 : ByteArray :=
  String.toUTF8 ("AR1gAR1mAR1nAR1pAR1qAR2PAR2QAR2SAR2TAR2ZAR2gAR2q")

private def s65 : ByteArray :=
  String.toUTF8 ("AAC3AAC4AAlkAAlmAR1gAR1mAR1nAR1pAR1qAR2PAR2QAR2SAR2TAR2ZAR2gAR2q")

private def s66 : ByteArray :=
  String.toUTF8 ("AR0AAR0HAR0IAR0KAR0LAR03AR06AR07AR08AR0+AR0/AR1IAR1QAR1a")

private def s67 : ByteArray :=
  String.toUTF8 ("AAlkAAlmAR0AAR0HAR0IAR0KAR0LAR03AR06AR07AR08AR0+AR0/AR1IAR1QAR1a")

private def s68 : ByteArray :=
  String.toUTF8 ("AQMwAQNL")

private def s69 : ByteArray :=
  String.toUTF8 ("AAC3AAC4AAMEAAMGAAMIAAMJAAMxAAMyAQMwAQNL")

private def s70 : ByteArray :=
  String.toUTF8 ("ARMAARMEARMFARMNARMPARMRARMTARMpARMqARMxARMyARM0ARM1ARM6ARM8ARNFARNHARNJARNLARNOARNQARNRARNXARNYARNdARNkARNmARNtARNwARN1")

private def s71 : ByteArray :=
  String.toUTF8 ("AAlRAAlTAAlkAAlmAAvmAAv0ABzQABzRABzSABzUABzyABz1ABz4ABz6ACDwACDxARMAARMEARMFARMNARMPARMRARMTARMpARMqARMxARMyARM0ARM1ARM6ARM7ARNFARNHARNJARNLARNOARNQARNRARNXARNYARNdARNkARNmARNtARNwARN1AR/QAR/SAR/TAR/U")

private def s72 : ByteArray :=
  String.toUTF8 ("AANwAAN0AAN1AAN4AAN6AAN+AAN/AAOAAAOEAAOFAAOGAAOHAAOIAAOLAAOMAAONAAOOAAOiAAOjAAPiAAPwAAQAAB0mAB0rAB1dAB1iAB1mAB1rAB2/AB3AAB8AAB8WAB8YAB8eAB8gAB9GAB9IAB9OAB9QAB9YAB9ZAB9aAB9bAB9cAB9dAB9eAB9fAB9+AB+AAB+1AB+2AB/F" ++
    "AB/GAB/UAB/WAB/cAB/dAB/wAB/yAB/1AB/2AB//ACEmACEnAKtlAKtmAQFAAQGPAQGgAQGhAdIAAdJG")

private def s73 : ByteArray :=
  String.toUTF8 ("AAC3AAC4AAMAAAMCAAMEAAMFAAMGAAMHAAMIAAMJAAMTAAMUAANCAANDAANFAANGAANwAAN4AAN6AAN+AAN/AAOAAAOEAAOFAAOGAAOHAAOIAAOLAAOMAAONAAOOAAOiAAOjAAPiAAPwAAQAAB0mAB0rAB1dAB1iAB1mAB1rAB2/AB3CAB8AAB8WAB8YAB8eAB8gAB9GAB9IAB9O" ++
    "AB9QAB9YAB9ZAB9aAB9bAB9cAB9dAB9eAB9fAB9+AB+AAB+1AB+2AB/FAB/GAB/UAB/WAB/cAB/dAB/wAB/yAB/1AB/2AB//ACBdACBeACEmACEnAKtlAKtmAQFAAQGPAQGgAQGhAdIAAdJG")

private def s74 : ByteArray :=
  String.toUTF8 ("AAqBAAqEAAqFAAqOAAqPAAqSAAqTAAqpAAqqAAqxAAqyAAq0AAq1AAq6AAq8AArGAArHAArKAArLAArOAArQAArRAArgAArkAArmAAryAAr5AAsA")

private def s75 : ByteArray :=
  String.toUTF8 ("AAlRAAlTAAlkAAlmAAqBAAqEAAqFAAqOAAqPAAqSAAqTAAqpAAqqAAqxAAqyAAq0AAq1AAq6AAq8AArGAArHAArKAArLAArOAArQAArRAArgAArkAArmAAryAAr5AAsAAKgwAKg6")

private def s76 : ByteArray :=
  String.toUTF8 ("AWEAAWE6")

private def s77 : ByteArray :=
  String.toUTF8 ("AAllAAlmAWEAAWE6")

private def s78 : ByteArray :=
  String.toUTF8 ("AAoBAAoEAAoFAAoLAAoPAAoRAAoTAAopAAoqAAoxAAoyAAo0AAo1AAo3AAo4AAo6AAo8AAo9AAo+AApDAApHAApJAApLAApOAApRAApSAApZAApdAApeAApfAApmAAp3")

private def s79 : ByteArray :=
  String.toUTF8 ("AAlRAAlTAAlkAAlmAAoBAAoEAAoFAAoLAAoPAAoRAAoTAAopAAoqAAoxAAoyAAo0AAo1AAo3AAo4AAo6AAo8AAo9AAo+AApDAApHAApJAApLAApOAApRAApSAApZAApdAApeAApfAApmAAp3AKgwAKg6")

private def s80 : ByteArray :=
  String.toUTF8 ("ABEAABIAADAuADAwADExADGPADIAADIfADJgADJ/AKlgAKl9AKwAANekANewANfHANfLANf8AP+gAP+/AP/CAP/IAP/KAP/QAP/SAP/YAP/aAP/d")

private def s81 : ByteArray :=
  String.toUTF8 ("ABEAABIAADABADAEADAIADASADATADAgADAuADAxADA3ADA4ADD7ADD8ADExADGPADIAADIfADJgADJ/AKlgAKl9AKwAANekANewANfHANfLANf8AP5FAP5HAP9hAP9mAP+gAP+/AP/CAP/IAP/KAP/QAP/SAP/YAP/aAP/d")

private def s82 : ByteArray :=
  String.toUTF8 ("AC6AAC6aAC6bAC70AC8AAC/WADAFADAGADAHADAIADAhADAqADA4ADA8ADQAAE3AAE4AAKAAAPkAAPpuAPpwAPraAW/iAW/kAW/wAW/yAgAAAqbgAqcAArc6ArdAArgeArggAs6iAs6wAuvhAuvwAu5eAvgAAvoeAwAAAxNLAxNQAyOw")

private def s83 : ByteArray :=
  String.toUTF8 ("AAC3AAC4AC6AAC6aAC6bAC70AC8AAC/WAC/wADAAADABADAEADAFADASADATADAgADAhADAuADAwADAxADA3ADBAADD7ADD8ADGQADGgADHAADHmADHvADHwADIgADJIADKAADKxADLAADLMADL/ADMAADNYADNxADN7ADOAADPgADP/ADQAAE3AAE4AAKAAAKcAAKcIAPkAAPpu" ++
    "APpwAPraAP5FAP5HAP9hAP9mAW/iAW/kAW/wAW/yAdNgAdNyAfJQAfJSAgAAAqbgAqcAArc6ArdAArgeArggAs6iAs6wAuvhAuvwAu5eAvgAAvoeAwAAAxNLAxNQAyOw")

private def s84 : ByteArray :=
  String.toUTF8 ("ABcgABc1")

private def s85 : ByteArray :=
  String.toUTF8 ("ABcgABc3")

private def s86 : ByteArray :=
  String.toUTF8 ("AQjgAQjzAQj0AQj2AQj7AQkA")

private def s87 : ByteArray :=
  String.toUTF8 ("AAWRAAXIAAXQAAXrAAXvAAX1APsdAPs3APs4APs9APs+APs/APtAAPtCAPtDAPtFAPtGAPtQ")

private def s88 : ByteArray :=
  String.toUTF8 ("AAMHAAMJAAWRAAXIAAXQAAXrAAXvAAX1APsdAPs3APs4APs9APs+APs/APtAAPtCAPtDAPtFAPtGAPtQ")

private def s89 : ByteArray :=
  String.toUTF8 ("ADBBADCXADCdADCgAbABAbEgAbEyAbEzAbFQAbFTAfIAAfIB")

private def s90 : ByteArray :=
  String.toUTF8 ("ADABADAEADAIADASADATADAgADAwADA2ADA3ADA4ADA8ADA+ADBBADCXADCZADChADD7ADD9AP5FAP5HAP9hAP9mAP9wAP9xAP+eAP+gAbABAbEgAbEyAbEzAbFQAbFTAfIAAfIB")

private def s91 : ByteArray :=
  String.toUTF8 ("AUQAAUZH")

private def s92 : ByteArray :=
  String.toUTF8 ("AWsAAWtGAWtQAWtaAWtbAWtiAWtjAWt4AWt9AWuQ")

private def s93 : ByteArray :=
  String.toUTF8 ("AeEAAeEtAeEwAeE+AeFAAeFKAeFOAeFQ")

private def s94 : ByteArray :=
  String.toUTF8 ("AQyAAQyzAQzAAQzzAQz6AQ0A")

private def s95 : ByteArray :=
  String.toUTF8 ("ACBaACBbACBdACBeAC4xAC4yAC5BAC5CAQyAAQyzAQzAAQzzAQz6AQ0A")

private def s96 : ByteArray :=
  String.toUTF8 ("AQMAAQMkAQMtAQMw")

private def s97 : ByteArray :=
  String.toUTF8 ("AKmAAKnOAKnQAKnaAKneAKng")

private def s98 : ByteArray :=
  String.toUTF8 ("AKmAAKnOAKnPAKnaAKneAKng")

private def s99 : ByteArray :=
  String.toUTF8 ("AKkAAKkuAKkvAKkw")

private def s100 : ByteArray :=
  String.toUTF8 ("AKkAAKkw")

private def s101 : ByteArray :=
  String.toUTF8 ("ADChADD7ADD9ADEAADHwADIAADLQADL/ADMAADNYAP9mAP9wAP9xAP+eAa/wAa/0Aa/1Aa/8Aa/9Aa//AbAAAbABAbEgAbEjAbFVAbFWAbFkAbFo")

private def s102 : ByteArray :=
  String.toUTF8 ("AAMFAAMGAAMjAAMkADABADAEADAIADASADATADAgADAwADA2ADA3ADA4ADA8ADA+ADCZADCdADCgADEAADHwADIAADLQADL/ADMAADNYAP5FAP5HAP9hAP+gAa/wAa/0Aa/1Aa/8Aa/9Aa//AbAAAbABAbEgAbEjAbFVAbFWAbFkAbFo")

private def s103 : ByteArray :=
  String.toUTF8 ("AR8AAR8RAR8SAR87AR8+AR9b")

private def s104 : ByteArray :=
  String.toUTF8 ("AQoAAQoEAQoFAQoHAQoMAQoUAQoVAQoYAQoZAQo2AQo4AQo7AQo/AQpJAQpQAQpZ")

private def s105 : ByteArray :=
  String.toUTF8 ("ABeAABfeABfgABfqABfwABf6ABngABoA")

private def s106 : ByteArray :=
  String.toUTF8 ("ARIAARISARITARJC")

private def s107 : ByteArray :=
  String.toUTF8 ("AArmAArwAKgwAKg6ARIAARISARITARJC")

private def s108 : ByteArray :=
  String.toUTF8 ("AW/kAW/lAYsAAYzWAYz/AY0A")

private def s109 : ByteArray :=
  String.toUTF8 ("AAyAAAyNAAyOAAyRAAySAAypAAyqAAy0AAy1AAy6AAy8AAzFAAzGAAzJAAzKAAzOAAzVAAzXAAzdAAzfAAzgAAzkAAzmAAzwAAzxAAz0")

private def s110 : ByteArray :=
  String.toUTF8 ("AAlRAAlTAAlkAAlmAAyAAAyNAAyOAAyRAAySAAypAAyqAAy0AAy1AAy6AAy8AAzFAAzGAAzJAAzKAAzOAAzVAAzXAAzdAAzfAAzgAAzkAAzmAAzwAAzxAAz0ABzQABzRABzSABzUABzaABzbABzyABzzABz0ABz1AKgwAKg2")

private def s111 : ByteArray :=
  String.toUTF8 ("AW1AAW16")

private def s112 : ByteArray :=
  String.toUTF8 ("ARCAARDDARDNARDO")

private def s113 : ByteArray :=
  String.toUTF8 ("AAlmAAlwAC4xAC4yAKgwAKg6ARCAARDDARDNARDO")

private def s114 : ByteArray :=
  String.toUTF8 ("ABogABpfABpgABp9ABp/ABqKABqQABqaABqgABqu")

private def s115 : ByteArray :=
  String.toUTF8 ("AA6BAA6DAA6EAA6FAA6GAA6LAA6MAA6kAA6lAA6mAA6nAA6+AA7AAA7FAA7GAA7HAA7IAA7PAA7QAA7aAA7cAA7g")

private def s116 : ByteArray :=
  String.toUTF8 ("AABBAABbAABhAAB7AACqAACrAAC6AAC7AADAAADXAADYAAD3AAD4AAK5AALgAALlAB0AAB0mAB0sAB1dAB1iAB1mAB1rAB14AB15AB2/AB4AAB8AACBxACByACB/ACCAACCQACCdACEqACEsACEyACEzACFOACFPACFgACGJACxgACyAAKciAKeIAKeLAKfOAKfQAKfSAKfTAKfU" ++
    "AKfVAKfdAKfyAKgAAKswAKtbAKtcAKtlAKtmAKtqAPsAAPsHAP8hAP87AP9BAP9bAQeAAQeGAQeHAQexAQeyAQe7Ad8AAd8fAd8lAd8r")

private def s117 : ByteArray :=
  String.toUTF8 ("AABBAABbAABhAAB7AACqAACrAAC3AAC4AAC6AAC7AADAAADXAADYAAD3AAD4AAK5AAK8AAK9AALHAALIAALJAALMAALNAALOAALXAALYAALZAALaAALgAALlAAMAAAMPAAMQAAMSAAMTAAMUAAMgAAMhAAMjAAMmAAMtAAMvAAMwAAMyAANYAANZAANeAANfAANjAANwAASFAASH" ++
    "AAlRAAlTABD7ABD8AB0AAB0mAB0sAB1dAB1iAB1mAB1rAB14AB15AB2/AB34AB35AB4AAB8AACAvACAwACBxACByACB/ACCAACCQACCdACDwACDxACEqACEsACEyACEzACFOACFPACFgACGJACxgACyAAC4XAC4YAKcAAKcIAKciAKeIAKeLAKfOAKfQAKfSAKfTAKfUAKfVAKfd" ++
    "AKfyAKgAAKkuAKkvAKswAKtbAKtcAKtlAKtmAKtqAPsAAPsHAP8hAP87AP9BAP9bAQeAAQeGAQeHAQexAQeyAQe7Ad8AAd8fAd8lAd8r")

private def s118 : ByteArray :=
  String.toUTF8 ("ABwAABw4ABw7ABxKABxNABxQ")

private def s119 : ByteArray :=
  String.toUTF8 ("ABkAABkfABkgABksABkwABk8ABlAABlBABlEABlQ")

private def s120 : ByteArray :=
  String.toUTF8 ("AAllAAlmABkAABkfABkgABksABkwABk8ABlAABlBABlEABlQ")

private def s121 : ByteArray :=
  String.toUTF8 ("AQYAAQc3AQdAAQdWAQdgAQdo")

private def s122 : ByteArray :=
  String.toUTF8 ("AQEHAQE0AQYAAQc3AQdAAQdWAQdgAQdo")

private def s123 : ByteArray :=
  String.toUTF8 ("AQAAAQAMAQANAQAnAQAoAQA7AQA8AQA+AQA/AQBOAQBQAQBeAQCAAQD7")

private def s124 : ByteArray :=
  String.toUTF8 ("AQAAAQAMAQANAQAnAQAoAQA7AQA8AQA+AQA/AQBOAQBQAQBeAQCAAQD7AQEAAQEDAQEHAQE0AQE3AQFA")

private def s125 : ByteArray :=
  String.toUTF8 ("AKTQAKUAAR+wAR+x")

private def s126 : ByteArray :=
  String.toUTF8 ("AAK8AAK9AALNAALOADAKADAMAKTQAKUAAR+wAR+x")

private def s127 : ByteArray :=
  String.toUTF8 ("AQKAAQKd")

private def s128 : ByteArray :=
  String.toUTF8 ("ACBaACBbAQKAAQKd")

private def s129 : ByteArray :=
  String.toUTF8 ("AQkgAQk6AQk/AQlA")

private def s130 : ByteArray :=
  String.toUTF8 ("AAC3AAC4AC4xAC4yAQkgAQk6AQk/AQlA")

private def s131 : ByteArray :=
  String.toUTF8 ("ARFQARF3")

private def s132 : ByteArray :=
  String.toUTF8 ("AAC3AAC4AAlkAAlwAKgwAKg6ARFQARF3")

private def s133 : ByteArray :=
  String.toUTF8 ("AR7gAR75")

private def s134 : ByteArray :=
  String.toUTF8 ("AAhAAAhcAAheAAhf")

private def s135 : ByteArray :=
  String.toUTF8 ("AAZAAAZBAAhAAAhcAAheAAhf")

private def s136 : ByteArray :=
  String.toUTF8 ("AQrAAQrnAQrrAQr3")

private def s137 : ByteArray :=
  String.toUTF8 ("AAZAAAZBAQrAAQrnAQrrAQr3")

private def s138 : ByteArray :=
  String.toUTF8 ("ARxwARyQARySARyoARypARy3")

private def s139 : ByteArray :=
  String.toUTF8 ("AW5AAW6b")

private def s140 : ByteArray :=
  String.toUTF8 ("AegAAejFAejHAejX")

private def s141 : ByteArray :=
  String.toUTF8 ("AQmgAQm4AQm8AQnQAQnSAQoA")

private def s142 : ByteArray :=
  String.toUTF8 ("AQmAAQmg")

private def s143 : ByteArray :=
  String.toUTF8 ("ACBdACBeAQmAAQmg")

private def s144 : ByteArray :=
  String.toUTF8 ("AA0AAA0NAA0OAA0RAA0SAA1FAA1GAA1JAA1KAA1QAA1UAA1kAA1mAA2A")

private def s145 : ByteArray :=
  String.toUTF8 ("AAlRAAlTAAlkAAlmAA0AAA0NAA0OAA0RAA0SAA1FAA1GAA1JAA1KAA1QAA1UAA1kAA1mAA2AABzaABzbABzyABzzAKgwAKgz")

private def s146 : ByteArray :=
  String.toUTF8 ("ARYAARZFARZQARZa")

private def s147 : ByteArray :=
  String.toUTF8 ("AKgwAKg6ARYAARZFARZQARZa")

private def s148 : ByteArray :=
  String.toUTF8 ("ABgAABgCABgEABgFABgGABgaABggABh5ABiAABirARZgARZt")

private def s149 : ByteArray :=
  String.toUTF8 ("ABgAABgaABggABh5ABiAABirACAvACAwADABADADADAIADAMARZgARZt")

private def s150 : ByteArray :=
  String.toUTF8 ("AWpAAWpfAWpgAWpqAWpuAWpw")

private def s151 : ByteArray :=
  String.toUTF8 ("AKrgAKr3AKvAAKvuAKvwAKv6")

private def s152 : ByteArray :=
  String.toUTF8 ("ARKAARKHARKIARKJARKKARKOARKPARKeARKfARKq")

private def s153 : ByteArray :=
  String.toUTF8 ("AApmAApwARKAARKHARKIARKJARKKARKOARKPARKeARKfARKq")

private def s154 : ByteArray :=
  String.toUTF8 ("ABAAABCgAKngAKn/AKpgAKqAARbQARbk")

private def s155 : ByteArray :=
  String.toUTF8 ("ABAAABCgAKkuAKkvAKngAKn/AKpgAKqAARbQARbk")

private def s156 : ByteArray :=
  String.toUTF8 ("AeTQAeT6")

private def s157 : ByteArray :=
  String.toUTF8 ("ARmgARmoARmqARnYARnaARnl")

private def s158 : ByteArray :=
  String.toUTF8 ("AAlkAAlmAAzmAAzwABzpABzqABzyABzzABz6ABz7AKgwAKg2ARmgARmoARmqARnYARnaARnl")

private def s159 : ByteArray :=
  String.toUTF8 ("AQqAAQqg")

private def s160 : ByteArray :=
  String.toUTF8 ("AQiAAQifAQinAQiw")

private def s161 : ByteArray :=
  String.toUTF8 ("ARQAARRcARRdARRi")

private def s162 : ByteArray :=
  String.toUTF8 ("AAfAAAf7AAf9AAgA")

private def s163 : ByteArray :=
  String.toUTF8 ("AAYMAAYNAAYbAAYcAAYfAAYgAAfAAAf7AAf9AAgAAP0+AP1A")

private def s164 : ByteArray :=
  String.toUTF8 ("AW/hAW/iAbFwAbL8")

private def s165 : ByteArray :=
  String.toUTF8 ("ABaAABad")

private def s166 : ByteArray :=
  String.toUTF8 ("ABxQAByA")

private def s167 : ByteArray :=
  String.toUTF8 ("AeXQAeX7AeX/AeYA")

private def s168 : ByteArray :=
  String.toUTF8 ("AAlkAAlmAeXQAeX7AeX/AeYA")

private def s169 : ByteArray :=
  String.toUTF8 ("AQwAAQxJ")

private def s170 : ByteArray :=
  String.toUTF8 ("ACBaACBbAC4wAC4xAQwAAQxJ")

private def s171 : ByteArray :=
  String.toUTF8 ("AAsBAAsEAAsFAAsNAAsPAAsRAAsTAAspAAsqAAsxAAsyAAs0AAs1AAs6AAs8AAtFAAtHAAtJAAtLAAtOAAtVAAtYAAtcAAteAAtfAAtkAAtmAAt4")

private def s172 : ByteArray :=
  String.toUTF8 ("AAlRAAlTAAlkAAlmAAsBAAsEAAsFAAsNAAsPAAsRAAsTAAspAAsqAAsxAAsyAAs0AAs1AAs6AAs8AAtFAAtHAAtJAAtLAAtOAAtVAAtYAAtcAAteAAtfAAtkAAtmAAt4ABzaABzbABzyABzz")

private def s173 : ByteArray :=
  String.toUTF8 ("AQSwAQTUAQTYAQT8")

private def s174 : ByteArray :=
  String.toUTF8 ("AAMBAAMCAAMEAAMFAAMLAAMMAANYAANZAQSwAQTUAQTYAQT8")

private def s175 : ByteArray :=
  String.toUTF8 ("AQSAAQSeAQSgAQSq")

private def s176 : ByteArray :=
  String.toUTF8 ("AQ9wAQ+K")

private def s177 : ByteArray :=
  String.toUTF8 ("AAZAAAZBAQryAQrzAQ9wAQ+K")

private def s178 : ByteArray :=
  String.toUTF8 ("AQhgAQiA")

private def s179 : ByteArray :=
  String.toUTF8 ("ARrAARr5")

private def s180 : ByteArray :=
  String.toUTF8 ("AQNQAQN7")

private def s181 : ByteArray :=
  String.toUTF8 ("AAC3AAC4AAMAAAMBAAMGAAMJAAMTAAMUAASDAASEAQNQAQN7")

private def s182 : ByteArray :=
  String.toUTF8 ("AKhAAKh4")

private def s183 : ByteArray :=
  String.toUTF8 ("ABgCABgEABgFABgGACAvACAwADACADADAKhAAKh4")

private def s184 : ByteArray :=
  String.toUTF8 ("AQtgAQtzAQt4AQuA")

private def s185 : ByteArray :=
  String.toUTF8 ("AQuAAQuSAQuZAQudAQupAQuw")

private def s186 : ByteArray :=
  String.toUTF8 ("AAZAAAZBAQuAAQuSAQuZAQudAQupAQuw")

private def s187 : ByteArray :=
  String.toUTF8 ("AQkAAQkcAQkfAQkg")

private def s188 : ByteArray :=
  String.toUTF8 ("AW8AAW9LAW9PAW+IAW+PAW+g")

private def s189 : ByteArray :=
  String.toUTF8 ("AQtAAQtWAQtYAQtg")

private def s190 : ByteArray :=
  String.toUTF8 ("AKkwAKlUAKlfAKlg")

private def s191 : ByteArray :=
  String.toUTF8 ("AQ0AAQ0oAQ0wAQ06")

private def s192 : ByteArray :=
  String.toUTF8 ("AAYMAAYNAAYbAAYcAAYfAAYgAAZAAAZBAAbUAAbVAQ0AAQ0oAQ0wAQ06")

private def s193 : ByteArray :=
  String.toUTF8 ("ABagABbrABbuABb5")

private def s194 : ByteArray :=
  String.toUTF8 ("ABagABb5")

private def s195 : ByteArray :=
  String.toUTF8 ("AAgAAAguAAgwAAg/")

private def s196 : ByteArray :=
  String.toUTF8 ("AAgAAAguAAgwAAg/AC4xAC4y")

private def s197 : ByteArray :=
  String.toUTF8 ("AQpgAQqA")

private def s198 : ByteArray :=
  String.toUTF8 ("AKiAAKjGAKjOAKja")

private def s199 : ByteArray :=
  String.toUTF8 ("AdgAAdqMAdqbAdqgAdqhAdqw")

private def s200 : ByteArray :=
  String.toUTF8 ("AQRQAQSA")

private def s201 : ByteArray :=
  String.toUTF8 ("AAC3AAC4AQRQAQSA")

private def s202 : ByteArray :=
  String.toUTF8 ("ARGAARHg")

private def s203 : ByteArray :=
  String.toUTF8 ("AAlRAAlSABzXABzYABzZABzaABzcABzeABzgABzhAKgwAKg2AKg4AKg5ARGAARHg")

private def s204 : ByteArray :=
  String.toUTF8 ("ARWAARW2ARW4ARXe")

private def s205 : ByteArray :=
  String.toUTF8 ("ARKwARLrARLwARL6")

private def s206 : ByteArray :=
  String.toUTF8 ("AAlkAAlmAKgwAKg6ARKwARLrARLwARL6")

private def s207 : ByteArray :=
  String.toUTF8 ("AA2BAA2EAA2FAA2XAA2aAA2yAA2zAA28AA29AA2+AA3AAA3HAA3KAA3LAA3PAA3VAA3WAA3XAA3YAA3gAA3mAA3wAA3yAA31ARHhARH1")

private def s208 : ByteArray :=
  String.toUTF8 ("AAlkAAlmAA2BAA2EAA2FAA2XAA2aAA2yAA2zAA28AA29AA2+AA3AAA3HAA3KAA3LAA3PAA3VAA3WAA3XAA3YAA3gAA3mAA3wAA3yAA31ABzyABzzARHhARH1")

private def s209 : ByteArray :=
  String.toUTF8 ("AQ8wAQ9a")

private def s210 : ByteArray :=
  String.toUTF8 ("AAZAAAZBAQ8wAQ9a")

private def s211 : ByteArray :=
  String.toUTF8 ("AQ8AAQ8o")

private def s212 : ByteArray :=
  String.toUTF8 ("ARDQARDpARDwARD6")

private def s213 : ByteArray :=
  String.toUTF8 ("ARpQARqj")

private def s214 : ByteArray :=
  String.toUTF8 ("ABuAABvAABzAABzI")

private def s215 : ByteArray :=
  String.toUTF8 ("ARvAARviARvwARv6")

private def s216 : ByteArray :=
  String.toUTF8 ("AAMAAAMCAAMDAAMEAAMNAAMOAAMQAAMRAAMtAAMuAAMxAAMyARvAARviARvwARv6")

private def s217 : ByteArray :=
  String.toUTF8 ("AKgAAKgt")

private def s218 : ByteArray :=
  String.toUTF8 ("AAlkAAlmAAnmAAnwAKgAAKgt")

private def s219 : ByteArray :=
  String.toUTF8 ("AAcAAAcOAAcPAAdLAAdNAAdQAAhgAAhr")

private def s220 : ByteArray :=
  String.toUTF8 ("AAMDAAMFAAMHAAMJAAMKAAMLAAMgAAMhAAMjAAMmAAMtAAMvAAMwAAMxAAYMAAYNAAYbAAYdAAYfAAYgAAZAAAZBAAZLAAZWAAZwAAZxAAcAAAcOAAcPAAdLAAdNAAdQAAhgAAhrAB34AB35AB36AB37")

private def s221 : ByteArray :=
  String.toUTF8 ("ABdgABdtABduABdxABdyABd0")

private def s222 : ByteArray :=
  String.toUTF8 ("ABc1ABc3ABdgABdtABduABdxABdyABd0")

private def s223 : ByteArray :=
  String.toUTF8 ("ARaAARa6ARbAARbK")

private def s224 : ByteArray :=
  String.toUTF8 ("AAlkAAlmAKgwAKg6ARaAARa6ARbAARbK")

private def s225 : ByteArray :=
  String.toUTF8 ("ABlQABluABlwABl1")

private def s226 : ByteArray :=
  String.toUTF8 ("AAMAAAMCAAMHAAMJAAMMAAMNABBAABBKABlQABluABlwABl1")

private def s227 : ByteArray :=
  String.toUTF8 ("ABmAABmsABmwABnKABnQABnbABneABng")

private def s228 : ByteArray :=
  String.toUTF8 ("AAuCAAuEAAuFAAuLAAuOAAuRAAuSAAuWAAuZAAubAAucAAudAAueAAugAAujAAulAAuoAAurAAuuAAu6AAu+AAvDAAvGAAvJAAvKAAvOAAvQAAvRAAvXAAvYAAvmAAv7AR/AAR/yAR//ASAA")

private def s229 : ByteArray :=
  String.toUTF8 ("AAlRAAlTAAlkAAlmAAuCAAuEAAuFAAuLAAuOAAuRAAuSAAuWAAuZAAubAAucAAudAAueAAugAAujAAulAAuoAAurAAuuAAu6AAu+AAvDAAvGAAvJAAvKAAvOAAvQAAvRAAvXAAvYAAvmAAv7ABzaABzbAKjzAKj0ARMBARMCARMDARMEARM7ARM9AR/AAR/yAR//ASAA")

private def s230 : ByteArray :=
  String.toUTF8 ("AW/gAW/hAXAAAYf4AYgAAYsAAY0AAY0J")

private def s231 : ByteArray :=
  String.toUTF8 ("AC/wADAAADHvADHwAW/gAW/hAXAAAYf4AYgAAYsAAY0AAY0J")

private def s232 : ByteArray :=
  String.toUTF8 ("AKqAAKrDAKrbAKrg")

private def s233 : ByteArray :=
  String.toUTF8 ("AAwAAAwNAAwOAAwRAAwSAAwpAAwqAAw6AAw8AAxFAAxGAAxJAAxKAAxOAAxVAAxXAAxYAAxbAAxdAAxeAAxgAAxkAAxmAAxwAAx3AAyA")

private def s234 : ByteArray :=
  String.toUTF8 ("AAlRAAlTAAlkAAlmAAwAAAwNAAwOAAwRAAwSAAwpAAwqAAw6AAw8AAxFAAxGAAxJAAxKAAxOAAxVAAxXAAxYAAxbAAxdAAxeAAxgAAxkAAxmAAxwAAx3AAyAABzaABzbABzyABzz")

private def s235 : ByteArray :=
  String.toUTF8 ("AC0wAC1oAC1vAC1xAC1/AC2A")

private def s236 : ByteArray :=
  String.toUTF8 ("AAMCAAMDAAMEAAMFAAMHAAMIAAMJAAMKAC0wAC1oAC1vAC1xAC1/AC2A")

private def s237 : ByteArray :=
  String.toUTF8 ("ABcAABcWABcfABcg")

private def s238 : ByteArray :=
  String.toUTF8 ("ABcAABcWABcfABcgABc1ABc3")

private def s239 : ByteArray :=
  String.toUTF8 ("AAeAAAey")

private def s240 : ByteArray :=
  String.toUTF8 ("AAYMAAYNAAYbAAYdAAYfAAYgAAZgAAZqAAeAAAeyAP3yAP3zAP39AP3+")

private def s241 : ByteArray :=
  String.toUTF8 ("AA4BAA47AA5AAA5c")

private def s242 : ByteArray :=
  String.toUTF8 ("AAK8AAK9AALXAALYAAMDAAMEAAMxAAMyAA4BAA47AA5AAA5c")

private def s243 : ByteArray :=
  String.toUTF8 ("AA8AAA9IAA9JAA9tAA9xAA+YAA+ZAA+9AA++AA/NAA/OAA/VAA/ZAA/b")

private def s244 : ByteArray :=
  String.toUTF8 ("AA8AAA9IAA9JAA9tAA9xAA+YAA+ZAA+9AA++AA/NAA/OAA/VAA/ZAA/bADAIADAM")

private def s245 : ByteArray :=
  String.toUTF8 ("ARSAARTIARTQARTa")

private def s246 : ByteArray :=
  String.toUTF8 ("AAlRAAlTAAlkAAlmABzyABzzAKgwAKg6ARSAARTIARTQARTa")

private def s247 : ByteArray :=
  String.toUTF8 ("AWpwAWq/AWrAAWrK")

private def s248 : ByteArray :=
  String.toUTF8 ("AQXAAQX0")

private def s249 : ByteArray :=
  String.toUTF8 ("AAMBAAMCAAMEAAMFAAMHAAMIAAMRAAMSAAMTAAMUAANeAANfAQXAAQX0")

private def s250 : ByteArray :=
  String.toUTF8 ("AeKQAeKv")

private def s251 : ByteArray :=
  String.toUTF8 ("AAK8AAK9AeKQAeKv")

private def s252 : ByteArray :=
  String.toUTF8 ("AROAAROKAROLAROMAROOAROPAROQARO2ARO3ARPBARPCARPDARPFARPGARPHARPLARPMARPWARPXARPZARPhARPj")

private def s253 : ByteArray :=
  String.toUTF8 ("AAzmAAzwABzyABzzABz0ABz1AKgwAKg2AKjxAKjyAROAAROKAROLAROMAROOAROPAROQARO2ARO3ARPBARPCARPDARPFARPGARPHARPLARPMARPWARPXARPZARPhARPj")

private def s254 : ByteArray :=
  String.toUTF8 ("AQOAAQOeAQOfAQOg")

private def s255 : ByteArray :=
  String.toUTF8 ("AKUAAKYs")

private def s256 : ByteArray :=
  String.toUTF8 ("AQVwAQV7AQV8AQWLAQWMAQWTAQWUAQWWAQWXAQWiAQWjAQWyAQWzAQW6AQW7AQW9")

private def s257 : ByteArray :=
  String.toUTF8 ("ARigARjzARj/ARkA")

private def s258 : ByteArray :=
  String.toUTF8 ("AeLAAeL6AeL/AeMA")

private def s259 : ByteArray :=
  String.toUTF8 ("AQOgAQPEAQPIAQPW")

private def s260 : ByteArray :=
  String.toUTF8 ("ASAAASOaASQAASRvASRwASR1ASSAASVE")

private def s261 : ByteArray :=
  String.toUTF8 ("AQ6AAQ6qAQ6rAQ6uAQ6wAQ6y")

private def s262 : ByteArray :=
  String.toUTF8 ("AAYMAAYNAAYbAAYcAAYfAAYgAAZgAAZqAQ6AAQ6qAQ6rAQ6uAQ6wAQ6y")

private def s263 : ByteArray :=
  String.toUTF8 ("AKAAAKSNAKSQAKTH")

private def s264 : ByteArray :=
  String.toUTF8 ("ADABADADADAIADASADAUADAcADD7ADD8AKAAAKSNAKSQAKTHAP9hAP9m")

private def s265 : ByteArray :=
  String.toUTF8 ("ARoAARpI")

private def s266 : ByteArray :=
  String.toUTF8 ("AAMAAANwAASFAASHAAZLAAZWAAZwAAZxAAlRAAlVABqwABrPABzQABzTABzUABzhABziABzpABztABzuABz0ABz1ABz4ABz6AB3AAB4AACAMACAOACDQACDxADAqADAuADCZADCbAP4AAP4QAP4gAP4uAQH9AQH+AQLgAQLhARM7ARM8Ac8AAc8uAc8wAc9HAdFnAdFqAdF7AdGD" ++
    "AdGFAdGMAdGqAdGuDgEADgHw")

private def s267 : ByteArray :=
  String.toUTF8 ("AAMPAAMQAAMSAAMTAAMUAAMgAAMhAAMjAAMmAAMtAAMvAAMwAAMyAANCAANDAANFAANGAANYAANZAANeAANfAANjAAlTAAlVABqwABrPAB3CAB34AB35AB36AB37AB4AACAMACAOACDQACDwAP4AAP4QAP4gAP4uAQH9AQH+Ac8AAc8uAc8wAc9HAdFnAdFqAdF7AdGDAdGFAdGM" ++
    "AdGqAdGuDgEADgHw")

private def s268 : ByteArray :=
  String.toUTF8 ("AAAAAABBAABbAABhAAB7AACqAACrAAC6AAC7AADAAADXAADYAAD3AAD4AAK5AALgAALlAALqAALsAAMAAAN0AAN1AAN+AAN/AAOFAAOGAAOHAAOIAAYFAAYGAAYMAAYNAAYbAAYcAAYfAAYgAAZAAAZBAAbdAAbeAAjiAAjjAAlkAAlmAA4/AA5AAA/VAA/ZABD7ABD8ABbrABbu" ++
    "ABc1ABc3ABgCABgEABgFABgGABzTABzUABzhABziABzpABztABzuABz0ABz1ABz4ABz6ABz7ACAAACAMACAOACBlACBmACBxACB0ACB/ACCAACCPACCgACDBACEAACEmACEnACEqACEsACEyACEzACFOACFPACFgACGJACGMACGQACQqACRAACRLACRgACgAACkAACt0ACt2ACuW" ++
    "ACuXACwAAC4AAC5eAC/wADAFADAGADAHADAIADAhADAwADA4ADA8ADBAADCbADCdADCgADChADD7ADD9ADGQADGgADHAADHmADHvADHwADIgADJgADJ/ADLQADL/ADMAADNYADQAAE3AAE4AAKcAAKciAKeIAKeLAKgwAKg6AKkuAKkvAKnPAKnQAKtbAKtcAKtqAKtsAP0+AP1A" ++
    "AP4QAP4aAP4wAP5TAP5UAP5nAP5oAP5sAP7/AP8AAP8BAP8hAP87AP9BAP9bAP9mAP9wAP9xAP+eAP+gAP/gAP/nAP/oAP/vAP/5AP/+AQEAAQEDAQEHAQE0AQE3AQFAAQGQAQGdAQHQAQH9AQLhAQL8AbygAbykAcwAAcz6Ac0AAc60Ac9QAc/EAdAAAdD2AdEAAdEnAdEpAdFn" ++
    "AdFqAdF7AdGDAdGFAdGMAdGqAdGuAdHrAdLAAdLUAdLgAdL0AdMAAdNXAdNgAdN5AdQAAdRVAdRWAdSdAdSeAdSgAdSiAdSjAdSlAdSnAdSpAdStAdSuAdS6AdS7AdS8AdS9AdTEAdTFAdUGAdUHAdULAdUNAdUVAdUWAdUdAdUeAdU6AdU7AdU/AdVAAdVFAdVGAdVHAdVKAdVR" ++
    "AdVSAdamAdaoAdfMAdfOAdgAAexxAey1Ae0BAe0+AfAAAfAsAfAwAfCUAfCgAfCvAfCxAfDAAfDBAfDQAfDRAfD2AfEAAfGuAfHmAfIAAfIBAfIDAfIQAfI8AfJAAfJJAfJQAfJSAfJgAfJmAfMAAfbYAfbcAfbtAfbwAfb9AfcAAfd3Afd7AffaAffgAffsAffwAffxAfgAAfgM" ++
    "AfgQAfhIAfhQAfhaAfhgAfiIAfiQAfiuAfiwAfi8AfjAAfjCAfkAAfpUAfpgAfpuAfpwAfp9AfqAAfqKAfqPAfrHAfrOAfrdAfrfAfrqAfrwAfr5AfsAAfuTAfuUAfv6DgABDgACDgAgDgCA")

private def s269 : ByteArray :=
  String.toUTF8 ("AAAAAABBAABbAABhAAB7AACqAACrAAC3AAC4AAC6AAC7AADAAADXAADYAAD3AAD4AAK5AAK8AAK9AALHAALIAALJAALMAALNAALOAALXAALYAALZAALaAALgAALlAALqAALsAAMAAAN+AAN/AAOFAAOGAAOHAAOIAAYFAAYGAAbdAAbeAAjiAAjjAA4/AA5AAA/VAA/ZACAAACAM" ++
    "ACAOACAvACAwACBPACBQACBaACBbACBdACBeACBlACBmACBxACB0ACB/ACCAACCPACCgACDBACEAACEmACEnACEqACEsACEyACEzACFOACFPACFgACGJACGMACGQACQqACRAACRLACRgACgAACkAACt0ACt2ACuWACuXACwAAC4AAC4XAC4YAC4wAC4yAC48AC49AC5BAC5CAC5D" ++
    "AC5EAC5eADAAADABADAEADAFADASADATADAgADAhADA2ADA3ADJIADJgADJ/ADKAADKxADLAADLMADLQADNxADN7ADOAADPgADP/ADQAAE3AAE4AAKcIAKciAKeIAKeLAKtbAKtcAKtqAKtsAP4QAP4aAP4wAP5FAP5HAP5TAP5UAP5nAP5oAP5sAP7/AP8AAP8BAP8hAP87AP9B" ++
    "AP9bAP9hAP/gAP/nAP/oAP/vAP/5AP/+AQGQAQGdAQHQAQH9AcwAAcz6Ac0AAc60Ac9QAc/EAdAAAdD2AdEAAdEnAdEpAdFnAdFqAdF7AdGDAdGFAdGMAdGqAdGuAdHrAdLAAdLUAdLgAdL0AdMAAdNXAdNyAdN5AdQAAdRVAdRWAdSdAdSeAdSgAdSiAdSjAdSlAdSnAdSpAdSt" ++
    "AdSuAdS6AdS7AdS8AdS9AdTEAdTFAdUGAdUHAdULAdUNAdUVAdUWAdUdAdUeAdU6AdU7AdU/AdVAAdVFAdVGAdVHAdVKAdVRAdVSAdamAdaoAdfMAdfOAdgAAexxAey1Ae0BAe0+AfAAAfAsAfAwAfCUAfCgAfCvAfCxAfDAAfDBAfDQAfDRAfD2AfEAAfGuAfHmAfIAAfIBAfID" ++
    "AfIQAfI8AfJAAfJJAfJgAfJmAfMAAfbYAfbcAfbtAfbwAfb9AfcAAfd3Afd7AffaAffgAffsAffwAffxAfgAAfgMAfgQAfhIAfhQAfhaAfhgAfiIAfiQAfiuAfiwAfi8AfjAAfjCAfkAAfpUAfpgAfpuAfpwAfp9AfqAAfqKAfqPAfrHAfrOAfrdAfrfAfrqAfrwAfr5AfsAAfuT" ++
    "AfuUAfv6DgABDgACDgAgDgCA")

private def script0 : String → Option (Nat → Bool)
  | "adlm" | "adlam" => some (inside s0)
  | "aghb" | "caucasianalbanian" => some (inside s2)
  | "ahom" => some (inside s4)
  | "arab" | "arabic" => some (inside s5)
  | "armi" | "imperialaramaic" => some (inside s7)
  | "armn" | "armenian" => some (inside s8)
  | "avst" | "avestan" => some (inside s10)
  | "bali" | "balinese" => some (inside s12)
  | "bamu" | "bamum" => some (inside s13)
  | "bass" | "bassavah" => some (inside s14)
  | "batk" | "batak" => some (inside s15)
  | "beng" | "bengali" => some (inside s16)
  | "bhks" | "bhaiksuki" => some (inside s18)
  | _ => none

private def script1 : String → Option (Nat → Bool)
  | "bopo" | "bopomofo" => some (inside s19)
  | "brah" | "brahmi" => some (inside s21)
  | "brai" | "braille" => some (inside s22)
  | "bugi" | "buginese" => some (inside s23)
  | "buhd" | "buhid" => some (inside s25)
  | "cakm" | "chakma" => some (inside s27)
  | "cans" | "canadianaboriginal" => some (inside s29)
  | "cari" | "carian" => some (inside s30)
  | "cham" => some (inside s32)
  | "cher" | "cherokee" => some (inside s33)
  | "chrs" | "chorasmian" => some (inside s35)
  | "copt" | "coptic" | "qaac" => some (inside s36)
  | "cpmn" | "cyprominoan" => some (inside s38)
  | _ => none

private def script2 : String → Option (Nat → Bool)
  | "cprt" | "cypriot" => some (inside s40)
  | "cyrl" | "cyrillic" => some (inside s42)
  | "deva" | "devanagari" => some (inside s44)
  | "diak" | "divesakuru" => some (inside s46)
  | "dogr" | "dogra" => some (inside s47)
  | "dsrt" | "deseret" => some (inside s49)
  | "dupl" | "duployan" => some (inside s50)
  | "egyp" | "egyptianhieroglyphs" => some (inside s52)
  | "elba" | "elbasan" => some (inside s53)
  | "elym" | "elymaic" => some (inside s55)
  | "ethi" | "ethiopic" => some (inside s56)
  | "gara" | "garay" => some (inside s58)
  | "geor" | "georgian" => some (inside s60)
  | _ => none

private def script3 : String → Option (Nat → Bool)
  | "glag" | "glagolitic" => some (inside s62)
  | "gong" | "gunjalagondi" => some (inside s64)
  | "gonm" | "masaramgondi" => some (inside s66)
  | "goth" | "gothic" => some (inside s68)
  | "gran" | "grantha" => some (inside s70)
  | "grek" | "greek" => some (inside s72)
  | "gujr" | "gujarati" => some (inside s74)
  | "gukh" | "gurungkhema" => some (inside s76)
  | "guru" | "gurmukhi" => some (inside s78)
  | "hang" | "hangul" => some (inside s80)
  | "hani" | "han" => some (inside s82)
  | "hano" | "hanunoo" => some (inside s84)
  | "hatr" | "hatran" => some (inside s86)
  | _ => none

private def script4 : String → Option (Nat → Bool)
  | "hebr" | "hebrew" => some (inside s87)
  | "hira" | "hiragana" => some (inside s89)
  | "hluw" | "anatolianhieroglyphs" => some (inside s91)
  | "hmng" | "pahawhhmong" => some (inside s92)
  | "hmnp" | "nyiakengpuachuehmong" => some (inside s93)
  | "hung" | "oldhungarian" => some (inside s94)
  | "ital" | "olditalic" => some (inside s96)
  | "java" | "javanese" => some (inside s97)
  | "kali" | "kayahli" => some (inside s99)
  | "kana" | "katakana" => some (inside s101)
  | "kawi" => some (inside s103)
  | "khar" | "kharoshthi" => some (inside s104)
  | "khmr" | "khmer" => some (inside s105)
  | _ => none

private def script5 : String → Option (Nat → Bool)
  | "khoj" | "khojki" => some (inside s106)
  | "kits" | "khitansmallscript" => some (inside s108)
  | "knda" | "kannada" => some (inside s109)
  | "krai" | "kiratrai" => some (inside s111)
  | "kthi" | "kaithi" => some (inside s112)
  | "lana" | "taitham" => some (inside s114)
  | "laoo" | "lao" => some (inside s115)
  | "latn" | "latin" => some (inside s116)
  | "lepc" | "lepcha" => some (inside s118)
  | "limb" | "limbu" => some (inside s119)
  | "lina" | "lineara" => some (inside s121)
  | "linb" | "linearb" => some (inside s123)
  | "lisu" => some (inside s125)
  | _ => none

private def script6 : String → Option (Nat → Bool)
  | "lyci" | "lycian" => some (inside s127)
  | "lydi" | "lydian" => some (inside s129)
  | "mahj" | "mahajani" => some (inside s131)
  | "maka" | "makasar" => some (inside s133)
  | "mand" | "mandaic" => some (inside s134)
  | "mani" | "manichaean" => some (inside s136)
  | "marc" | "marchen" => some (inside s138)
  | "medf" | "medefaidrin" => some (inside s139)
  | "mend" | "mendekikakui" => some (inside s140)
  | "merc" | "meroiticcursive" => some (inside s141)
  | "mero" | "meroitichieroglyphs" => some (inside s142)
  | "mlym" | "malayalam" => some (inside s144)
  | "modi" => some (inside s146)
  | _ => none

private def script7 : String → Option (Nat → Bool)
  | "mong" | "mongolian" => some (inside s148)
  | "mroo" | "mro" => some (inside s150)
  | "mtei" | "meeteimayek" => some (inside s151)
  | "mult" | "multani" => some (inside s152)
  | "mymr" | "myanmar" => some (inside s154)
  | "nagm" | "nagmundari" => some (inside s156)
  | "nand" | "nandinagari" => some (inside s157)
  | "narb" | "oldnortharabian" => some (inside s159)
  | "nbat" | "nabataean" => some (inside s160)
  | "newa" => some (inside s161)
  | "nkoo" | "n’ko" | "nko" => some (inside s162)
  | "nshu" | "nüshu" | "nushu" => some (inside s164)
  | "ogam" | "ogham" => some (inside s165)
  | _ => none

private def script8 : String → Option (Nat → Bool)
  | "olck" | "olchiki" => some (inside s166)
  | "onao" | "olonal" => some (inside s167)
  | "orkh" | "oldturkic" => some (inside s169)
  | "orya" | "oriya" => some (inside s171)
  | "osge" | "osage" => some (inside s173)
  | "osma" | "osmanya" => some (inside s175)
  | "ougr" | "olduyghur" => some (inside s176)
  | "palm" | "palmyrene" => some (inside s178)
  | "pauc" | "paucinhau" => some (inside s179)
  | "perm" | "oldpermic" => some (inside s180)
  | "phag" | "phagspa" => some (inside s182)
  | "phli" | "inscriptionalpahlavi" => some (inside s184)
  | "phlp" | "psalterpahlavi" => some (inside s185)
  | _ => none

private def script9 : String → Option (Nat → Bool)
  | "phnx" | "phoenician" => some (inside s187)
  | "plrd" | "miao" => some (inside s188)
  | "prti" | "inscriptionalparthian" => some (inside s189)
  | "rjng" | "rejang" => some (inside s190)
  | "rohg" | "hanifirohingya" => some (inside s191)
  | "runr" | "runic" => some (inside s193)
  | "samr" | "samaritan" => some (inside s195)
  | "sarb" | "oldsoutharabian" => some (inside s197)
  | "saur" | "saurashtra" => some (inside s198)
  | "sgnw" | "signwriting" => some (inside s199)
  | "shaw" | "shavian" => some (inside s200)
  | "shrd" | "sharada" => some (inside s202)
  | "sidd" | "siddham" => some (inside s204)
  | _ => none

private def script10 : String → Option (Nat → Bool)
  | "sind" | "khudawadi" => some (inside s205)
  | "sinh" | "sinhala" => some (inside s207)
  | "sogd" | "sogdian" => some (inside s209)
  | "sogo" | "oldsogdian" => some (inside s211)
  | "sora" | "sorasompeng" => some (inside s212)
  | "soyo" | "soyombo" => some (inside s213)
  | "sund" | "sundanese" => some (inside s214)
  | "sunu" | "sunuwar" => some (inside s215)
  | "sylo" | "sylotinagri" => some (inside s217)
  | "syrc" | "syriac" => some (inside s219)
  | "tagb" | "tagbanwa" => some (inside s221)
  | "takr" | "takri" => some (inside s223)
  | "tale" | "taile" => some (inside s225)
  | _ => none

private def script11 : String → Option (Nat → Bool)
  | "talu" | "newtailue" => some (inside s227)
  | "taml" | "tamil" => some (inside s228)
  | "tang" | "tangut" => some (inside s230)
  | "tavt" | "taiviet" => some (inside s232)
  | "telu" | "telugu" => some (inside s233)
  | "tfng" | "tifinagh" => some (inside s235)
  | "tglg" | "tagalog" => some (inside s237)
  | "thaa" | "thaana" => some (inside s239)
  | "thai" => some (inside s241)
  | "tibt" | "tibetan" => some (inside s243)
  | "tirh" | "tirhuta" => some (inside s245)
  | "tnsa" | "tangsa" => some (inside s247)
  | "todr" | "todhri" => some (inside s248)
  | _ => none

private def script12 : String → Option (Nat → Bool)
  | "toto" => some (inside s250)
  | "tutg" | "tulutigalari" => some (inside s252)
  | "ugar" | "ugaritic" => some (inside s254)
  | "vaii" | "vai" => some (inside s255)
  | "vith" | "vithkuqi" => some (inside s256)
  | "wara" | "warangciti" => some (inside s257)
  | "wcho" | "wancho" => some (inside s258)
  | "xpeo" | "oldpersian" => some (inside s259)
  | "xsux" | "cuneiform" => some (inside s260)
  | "yezi" | "yezidi" => some (inside s261)
  | "yiii" | "yi" => some (inside s263)
  | "zanb" | "zanabazarsquare" => some (inside s265)
  | "zinh" | "inherited" | "qaai" => some (inside s266)
  | _ => none

private def script13 : String → Option (Nat → Bool)
  | "zyyy" | "common" => some (inside s268)
  | _ => none

def script (s : String) : Option (Nat → Bool) :=
  script0 s <|> script1 s <|> script2 s <|> script3 s <|> script4 s <|> script5 s <|> script6 s <|> script7 s <|> script8 s <|> script9 s <|> script10 s <|> script11 s <|> script12 s <|> script13 s

private def extension0 : String → Option (Nat → Bool)
  | "adlm" | "adlam" => some (inside s1)
  | "aghb" | "caucasianalbanian" => some (inside s3)
  | "ahom" => some (inside s4)
  | "arab" | "arabic" => some (inside s6)
  | "armi" | "imperialaramaic" => some (inside s7)
  | "armn" | "armenian" => some (inside s9)
  | "avst" | "avestan" => some (inside s11)
  | "bali" | "balinese" => some (inside s12)
  | "bamu" | "bamum" => some (inside s13)
  | "bass" | "bassavah" => some (inside s14)
  | "batk" | "batak" => some (inside s15)
  | "beng" | "bengali" => some (inside s17)
  | "bhks" | "bhaiksuki" => some (inside s18)
  | _ => none

private def extension1 : String → Option (Nat → Bool)
  | "bopo" | "bopomofo" => some (inside s20)
  | "brah" | "brahmi" => some (inside s21)
  | "brai" | "braille" => some (inside s22)
  | "bugi" | "buginese" => some (inside s24)
  | "buhd" | "buhid" => some (inside s26)
  | "cakm" | "chakma" => some (inside s28)
  | "cans" | "canadianaboriginal" => some (inside s29)
  | "cari" | "carian" => some (inside s31)
  | "cham" => some (inside s32)
  | "cher" | "cherokee" => some (inside s34)
  | "chrs" | "chorasmian" => some (inside s35)
  | "copt" | "coptic" | "qaac" => some (inside s37)
  | "cpmn" | "cyprominoan" => some (inside s39)
  | _ => none

private def extension2 : String → Option (Nat → Bool)
  | "cprt" | "cypriot" => some (inside s41)
  | "cyrl" | "cyrillic" => some (inside s43)
  | "deva" | "devanagari" => some (inside s45)
  | "diak" | "divesakuru" => some (inside s46)
  | "dogr" | "dogra" => some (inside s48)
  | "dsrt" | "deseret" => some (inside s49)
  | "dupl" | "duployan" => some (inside s51)
  | "egyp" | "egyptianhieroglyphs" => some (inside s52)
  | "elba" | "elbasan" => some (inside s54)
  | "elym" | "elymaic" => some (inside s55)
  | "ethi" | "ethiopic" => some (inside s57)
  | "gara" | "garay" => some (inside s59)
  | "geor" | "georgian" => some (inside s61)
  | _ => none

private def extension3 : String → Option (Nat → Bool)
  | "glag" | "glagolitic" => some (inside s63)
  | "gong" | "gunjalagondi" => some (inside s65)
  | "gonm" | "masaramgondi" => some (inside s67)
  | "goth" | "gothic" => some (inside s69)
  | "gran" | "grantha" => some (inside s71)
  | "grek" | "greek" => some (inside s73)
  | "gujr" | "gujarati" => some (inside s75)
  | "gukh" | "gurungkhema" => some (inside s77)
  | "guru" | "gurmukhi" => some (inside s79)
  | "hang" | "hangul" => some (inside s81)
  | "hani" | "han" => some (inside s83)
  | "hano" | "hanunoo" => some (inside s85)
  | "hatr" | "hatran" => some (inside s86)
  | _ => none

private def extension4 : String → Option (Nat → Bool)
  | "hebr" | "hebrew" => some (inside s88)
  | "hira" | "hiragana" => some (inside s90)
  | "hluw" | "anatolianhieroglyphs" => some (inside s91)
  | "hmng" | "pahawhhmong" => some (inside s92)
  | "hmnp" | "nyiakengpuachuehmong" => some (inside s93)
  | "hung" | "oldhungarian" => some (inside s95)
  | "ital" | "olditalic" => some (inside s96)
  | "java" | "javanese" => some (inside s98)
  | "kali" | "kayahli" => some (inside s100)
  | "kana" | "katakana" => some (inside s102)
  | "kawi" => some (inside s103)
  | "khar" | "kharoshthi" => some (inside s104)
  | "khmr" | "khmer" => some (inside s105)
  | _ => none

private def extension5 : String → Option (Nat → Bool)
  | "khoj" | "khojki" => some (inside s107)
  | "kits" | "khitansmallscript" => some (inside s108)
  | "knda" | "kannada" => some (inside s110)
  | "krai" | "kiratrai" => some (inside s111)
  | "kthi" | "kaithi" => some (inside s113)
  | "lana" | "taitham" => some (inside s114)
  | "laoo" | "lao" => some (inside s115)
  | "latn" | "latin" => some (inside s117)
  | "lepc" | "lepcha" => some (inside s118)
  | "limb" | "limbu" => some (inside s120)
  | "lina" | "lineara" => some (inside s122)
  | "linb" | "linearb" => some (inside s124)
  | "lisu" => some (inside s126)
  | _ => none

private def extension6 : String → Option (Nat → Bool)
  | "lyci" | "lycian" => some (inside s128)
  | "lydi" | "lydian" => some (inside s130)
  | "mahj" | "mahajani" => some (inside s132)
  | "maka" | "makasar" => some (inside s133)
  | "mand" | "mandaic" => some (inside s135)
  | "mani" | "manichaean" => some (inside s137)
  | "marc" | "marchen" => some (inside s138)
  | "medf" | "medefaidrin" => some (inside s139)
  | "mend" | "mendekikakui" => some (inside s140)
  | "merc" | "meroiticcursive" => some (inside s141)
  | "mero" | "meroitichieroglyphs" => some (inside s143)
  | "mlym" | "malayalam" => some (inside s145)
  | "modi" => some (inside s147)
  | _ => none

private def extension7 : String → Option (Nat → Bool)
  | "mong" | "mongolian" => some (inside s149)
  | "mroo" | "mro" => some (inside s150)
  | "mtei" | "meeteimayek" => some (inside s151)
  | "mult" | "multani" => some (inside s153)
  | "mymr" | "myanmar" => some (inside s155)
  | "nagm" | "nagmundari" => some (inside s156)
  | "nand" | "nandinagari" => some (inside s158)
  | "narb" | "oldnortharabian" => some (inside s159)
  | "nbat" | "nabataean" => some (inside s160)
  | "newa" => some (inside s161)
  | "nkoo" | "n’ko" | "nko" => some (inside s163)
  | "nshu" | "nüshu" | "nushu" => some (inside s164)
  | "ogam" | "ogham" => some (inside s165)
  | _ => none

private def extension8 : String → Option (Nat → Bool)
  | "olck" | "olchiki" => some (inside s166)
  | "onao" | "olonal" => some (inside s168)
  | "orkh" | "oldturkic" => some (inside s170)
  | "orya" | "oriya" => some (inside s172)
  | "osge" | "osage" => some (inside s174)
  | "osma" | "osmanya" => some (inside s175)
  | "ougr" | "olduyghur" => some (inside s177)
  | "palm" | "palmyrene" => some (inside s178)
  | "pauc" | "paucinhau" => some (inside s179)
  | "perm" | "oldpermic" => some (inside s181)
  | "phag" | "phagspa" => some (inside s183)
  | "phli" | "inscriptionalpahlavi" => some (inside s184)
  | "phlp" | "psalterpahlavi" => some (inside s186)
  | _ => none

private def extension9 : String → Option (Nat → Bool)
  | "phnx" | "phoenician" => some (inside s187)
  | "plrd" | "miao" => some (inside s188)
  | "prti" | "inscriptionalparthian" => some (inside s189)
  | "rjng" | "rejang" => some (inside s190)
  | "rohg" | "hanifirohingya" => some (inside s192)
  | "runr" | "runic" => some (inside s194)
  | "samr" | "samaritan" => some (inside s196)
  | "sarb" | "oldsoutharabian" => some (inside s197)
  | "saur" | "saurashtra" => some (inside s198)
  | "sgnw" | "signwriting" => some (inside s199)
  | "shaw" | "shavian" => some (inside s201)
  | "shrd" | "sharada" => some (inside s203)
  | "sidd" | "siddham" => some (inside s204)
  | _ => none

private def extension10 : String → Option (Nat → Bool)
  | "sind" | "khudawadi" => some (inside s206)
  | "sinh" | "sinhala" => some (inside s208)
  | "sogd" | "sogdian" => some (inside s210)
  | "sogo" | "oldsogdian" => some (inside s211)
  | "sora" | "sorasompeng" => some (inside s212)
  | "soyo" | "soyombo" => some (inside s213)
  | "sund" | "sundanese" => some (inside s214)
  | "sunu" | "sunuwar" => some (inside s216)
  | "sylo" | "sylotinagri" => some (inside s218)
  | "syrc" | "syriac" => some (inside s220)
  | "tagb" | "tagbanwa" => some (inside s222)
  | "takr" | "takri" => some (inside s224)
  | "tale" | "taile" => some (inside s226)
  | _ => none

private def extension11 : String → Option (Nat → Bool)
  | "talu" | "newtailue" => some (inside s227)
  | "taml" | "tamil" => some (inside s229)
  | "tang" | "tangut" => some (inside s231)
  | "tavt" | "taiviet" => some (inside s232)
  | "telu" | "telugu" => some (inside s234)
  | "tfng" | "tifinagh" => some (inside s236)
  | "tglg" | "tagalog" => some (inside s238)
  | "thaa" | "thaana" => some (inside s240)
  | "thai" => some (inside s242)
  | "tibt" | "tibetan" => some (inside s244)
  | "tirh" | "tirhuta" => some (inside s246)
  | "tnsa" | "tangsa" => some (inside s247)
  | "todr" | "todhri" => some (inside s249)
  | _ => none

private def extension12 : String → Option (Nat → Bool)
  | "toto" => some (inside s251)
  | "tutg" | "tulutigalari" => some (inside s253)
  | "ugar" | "ugaritic" => some (inside s254)
  | "vaii" | "vai" => some (inside s255)
  | "vith" | "vithkuqi" => some (inside s256)
  | "wara" | "warangciti" => some (inside s257)
  | "wcho" | "wancho" => some (inside s258)
  | "xpeo" | "oldpersian" => some (inside s259)
  | "xsux" | "cuneiform" => some (inside s260)
  | "yezi" | "yezidi" => some (inside s262)
  | "yiii" | "yi" => some (inside s264)
  | "zanb" | "zanabazarsquare" => some (inside s265)
  | "zinh" | "inherited" | "qaai" => some (inside s267)
  | _ => none

private def extension13 : String → Option (Nat → Bool)
  | "zyyy" | "common" => some (inside s269)
  | _ => none

def extension (s : String) : Option (Nat → Bool) :=
  extension0 s <|> extension1 s <|> extension2 s <|> extension3 s <|> extension4 s <|> extension5 s <|> extension6 s <|> extension7 s <|> extension8 s <|> extension9 s <|> extension10 s <|> extension11 s <|> extension12 s <|> extension13 s

end Tuc.RegexScripts
