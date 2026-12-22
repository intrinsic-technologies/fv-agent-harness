import Harness.Proofs.Controller.ParseCopyNext
import Harness.Proofs.Controller.ParseChar
import Harness.Proofs.Controller.ParseIdStores
import Harness.Proofs.Broker.Fill

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Controller
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

namespace Parsing
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {cnt size calls idx seen off : Nat}
  {ch tag : UInt8} {name body rest : Bytes} {keys olds : List Bytes}
  {item : Harness.Item} {batch todo : List Harness.Item} {call : Harness.Call}

omit [Bindings] in
theorem writeOffset (k i : Nat) :
    idsAddr + ((word (65*k) + (word (i+1) <<< 0) + 0) <<< 0) + 0 =
      bump (idByte k 1) i := by
  rw [BitVec.shiftLeft_zero,BitVec.shiftLeft_zero,plus_zero,plus_zero,
    ← BitVec.add_assoc,idPtr,candidateOffset,Nat.add_comm i 1]

variable [Separate σ]
theorem copyByte (p : Writer img origin k d.length i s) (f : parseCode.found img)
    (lt : i < d.length) (fit : d.length ≤ 64) (klt : k < 4096)
    (src : ByteSource s (gpr s 9) d) (ok : Harness.idChar d[i] = true) :
    ∃ t, Compiled.ByteStep parseCode s t (bump (idByte k 1) i) d[i] ∧
      Writer img origin k d.length (i+1) t := by
  have active := p.active
  rw [copyPC,ite_eq_right (Nat.ne_of_lt lt)] at active
  obtain ⟨a,pa,qa,byte,index,slot,neg⟩ := readChar (active.atPc.site f) src p.index lt ok
  obtain ⟨b,pb,eb⟩ := at730 pa
  obtain ⟨c,pc,ec⟩ := at734 pb
  have qc := (qa.write eb).write ec
  have act := (active.read (p := locals) pc (qc 4 (by decide)) (qc 5 (by decide))).atEnd
  have addr : gpr c 12 + (gpr c 8 <<< 0) + 0 = bump (idByte k 1) i := by
    rw [ec,eb,slot,p.slot,index]
    exact writeOffset k i
  obtain ⟨m,w⟩ := at73b pc.toSite (by
    rw [addr,candidateOffset]; exact (idPort act.space klt (by omega)).2)
  rw [addr] at w
  have below := keyOrder (i := k+1) (j := 4096) klt
  rw [keyNext] at below
  have delta := Patch.addName (k := k) w.change
    (by rw [candidateOffset,idNat klt (by omega)]; omega)
    (by rw [candidateOffset,idNat klt (by omega)]; omega)
  have start := (act.changed delta (.single act.atPc.rip w.checked) w.ready w.rip
    (by rw [w.regs]) (by rw [w.regs])).atEnd
  have stable := qc.same w.regs
  have h : gpr m 13 = word (i+1) := by rw [w.regs,ec,eb]; exact index
  have base : gpr m 10 = -word d.length := by rw [w.regs,ec,eb]; exact neg.trans p.negated
  have offset : gpr m 11 = word (65*k) := by rw [w.regs,ec,eb]; exact slot.trans p.slot
  obtain ⟨t,pt,post⟩ := copyNext start f h ((stable 6 (by decide)).trans p.count)
    base offset (p.stable.then stable) lt (by omega)
  have value : octet c 2 = d[i].toBitVec := by rw [octet,ec,eb]; exact byte
  exact ⟨t,w.pass pc pt (by rw [value]),post⟩

end Parsing

end JobChannel.Controller
