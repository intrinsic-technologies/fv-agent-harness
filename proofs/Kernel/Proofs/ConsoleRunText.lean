import Kernel.Proofs.ConsoleRunNumbers

noncomputable section

namespace Kernel.Proofs.Direct.Console.Report
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Spec.PacketFilter
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def firstText (d : Destination) (mac : MacAddr) (hv up : Bool) : List UInt8 :=
  ([hvDigit hv] ++ platform) ++ (Hex.hexMac (if up then mac else zeroMac)).toUTF8.data.toList ++
  localText d ++ (Hex.hexMac d.router).toUTF8.data.toList

def lastText (d : Destination) (up : Bool) (count : Nat) : List UInt8 :=
  peerText d ++ commandsText count ++ ending up

def text (d : Destination) (mac : MacAddr) (hv up : Bool) (count : Nat) : List UInt8 :=
  banner ++ (firstText d mac hv up ++ lastText d up count)

theorem firstLength (d : Destination) (mac : MacAddr) (hv up : Bool) : (firstText d mac hv up).length = 152 := by
  simp only [firstText,List.length_append,Hex.mac_length,localLength]
  rfl

theorem textLength (d : Destination) (mac : MacAddr) (hv up : Bool) (count : Nat) :
    (text d mac hv up count).length = 204 + (ending up).length := by
  simp only [text,lastText,List.length_append,firstLength,peerLength,commandsLength]
  have len : banner.length = 16 := rfl
  omega

private theorem bytes_append (a b : String) :
    (a ++ b).toUTF8.data.toList = a.toUTF8.data.toList ++ b.toUTF8.data.toList :=
  ByteArray.toList_data_append

private theorem digit_text (hv : Bool) :
    (if hv then "1" else "0").toUTF8.data.toList = [hvDigit hv] := by cases hv <;> rfl

private theorem status_text (up : Bool) :
    (if up then " online link observed RX=32 SQ/CQ TX=0/0 RX=0/1 db=1040/1044"
      else " offline").toUTF8.data.toList = statusText up := by cases up <;> rfl

def message (d : Destination) (mac : MacAddr) (hv up : Bool) (count : Nat) :=
  "FV metal c6i hv=" ++ (if hv then "1" else "0") ++
  " RAM=1+252GiB modules=normalized\r\n" ++
  "PCI 2e:01.0 30:00.0 a8000000 a8004000 22fffd000000 c1:00.0 ea600000\r\n" ++
  "filter hex " ++ Hex.hexMac (if up then mac else zeroMac) ++ " " ++
  Hex.hexDigits d.localIp.toNat 8 ++ " -> " ++ Hex.hexMac d.router ++
  " " ++ Hex.hexDigits d.peerIp.toNat 8 ++ (":" ++ Hex.hexDigits d.peerPort.toNat 4) ++
  "\r\nENA submitted hex=" ++ Hex.hexDigits count 2 ++
  (if up then " online link observed RX=32 SQ/CQ TX=0/0 RX=0/1 db=1040/1044" else " offline") ++
  "\r\nBOOT LOG END\r\n"

theorem text_bytes (d : Destination) (mac : MacAddr) (hv up : Bool) (count : Nat) :
    (message d mac hv up count).toUTF8.data.toList = text d mac hv up count := by
  simp only [message,bytes_append,digit_text,status_text,text,firstText,lastText,ending,
    platform,localText,peerText,commandsText,List.append_assoc]
  rfl

theorem exactReport (d : Destination) (mac : MacAddr) (hv up : Bool) (count : Nat) :
    bootReport d mac hv up count = setupLog ++ Tx.writes (text d mac hv up count) := by
  change setupLog ++ Tx.writes (message d mac hv up count).toUTF8.data.toList = _
  rw [text_bytes]

end Kernel.Proofs.Direct.Console.Report
