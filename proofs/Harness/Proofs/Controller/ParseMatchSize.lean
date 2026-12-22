import Harness.Proofs.Controller.ParseCompare
import Harness.Proofs.Controller.ParseMatchSites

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
variable [DataModel σ] {cnt size calls idx seen next off : Nat}
  {ch tag : UInt8} {name body rest : Bytes} {keys olds : List Bytes}
  {item : Harness.Item} {batch todo : List Harness.Item} {call : Harness.Call}

section
omit [Bindings] translation events [MemoryModel σ] [DataModel σ]

theorem scale64 (k : Nat) : word k <<< 6 = word (64*k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [word,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
  rw [Nat.mod_mul_mod,Nat.mul_comm]

theorem scale65 (k : Nat) : word (64*k) + word k = word (65*k) := by
  rw [show 65*k = 64*k+k by omega]
  exact (BitVec.ofNat_add ..).symm

theorem addr65 (k : Nat) : idsAddr + (word (65*k) <<< 0) + 0 = idByte k 0 := by
  rw [BitVec.shiftLeft_zero]; exact idPtr k 0

theorem compareSizes (a : n < 256) (b : k < 256) :
    (n.toUInt8.toBitVec == k.toUInt8.toBitVec) = decide (n = k) := by
  by_cases eq : n = k
  · simp [eq]
  · rw [decide_eq_false eq]
    apply beq_eq_false_iff_ne.mpr
    intro same
    have e := congrArg UInt8.toNat (UInt8.toBitVec_inj.mp same)
    rw [encodeSize a,encodeSize b] at e
    exact eq e

theorem candidateStep (i : Nat) : idByte i 1 + 65 = idByte (i+1) 1 := by
  rw [idByte,idByte,keyNext,show key i + 65 + 1 = key i + 1 + 65 by omega]
  exact (BitVec.ofNat_add ..).symm

theorem candidateOffset (i j : Nat) : bump (idByte i 1) j = idByte i (1+j) := by
  rw [idByte,idByte,← Nat.add_assoc]
  exact (BitVec.ofNat_add ..).symm

end

theorem KeyAt.source (r : KeyAt s k raw) (storage : Storage s) :
    ByteSource s (idByte k 1) raw := by
  refine ⟨?_,r.bytes⟩
  intro i hi
  have size : raw.length ≤ 64 := r.fits.2
  rw [candidateOffset]
  exact (idPort storage r.limit (by omega)).1

theorem compareSize (p : Active img s 0x699) (f : parseCode.found img)
    (prev : KeyAt s k raw) (slot : gpr s 11 = word k)
    (len : memLoad s.external totalSlot 64 = word n) (small : n < 256) :
    ∃ t, Compiled.Cursor parseCode s t (if raw.length = n then 0x6b4 else 0x688) ∧ Minor s t := by
  obtain ⟨a,pa,ea⟩ := at699 (p.start f)
  obtain ⟨b,pb,eb⟩ := at69c pa
  obtain ⟨c,pc,ec⟩ := at6a0 pb
  obtain ⟨d,pd,ed⟩ := at6a3 pc
  have base : gpr d 5 = basePtr := by rw [ed,ec,eb,ea]; exact p.bp
  have space := p.space.move (Binary.Change.still (lo := 0) (hi := 0) pd.mem)
  obtain ⟨e,pe,ee⟩ := at6aa pd (by rw [base]; exact space.stack.read _ _)
  rw [base,pd.mem,show basePtr + (-56#64) = totalSlot from rfl,len] at ee
  rw [slot] at ea
  have off : gpr a 2 = word k := by rw [ea]; rfl
  rw [off,scale64] at eb
  have keyIdx : gpr b 11 = word k := by rw [eb,ea]; exact slot
  have scaled : gpr b 2 = word (64*k) := by rw [eb]; rfl
  rw [keyIdx,scaled,scale65] at ec
  have addr : gpr e 8 + (gpr e 2 <<< 0) + 0 = idByte k 0 := by
    rw [ee,ed,ec]; exact addr65 _
  have source := (idPort p.space prev.limit (off := 0) (by decide)).1
  obtain ⟨g,pg,eg,fg⟩ := at6ae pe (by rw [addr]; exact
    (Binary.Change.still (lo := 0) (hi := 0) pe.mem).read source)
  obtain ⟨t,pt,et⟩ := at6b2 pg
  have low : octet e 12 = n.toUInt8.toBitVec := by rw [octet,ee]; exact lowByte small
  have fit : raw.length ≤ 64 := prev.fits.2
  rw [fg,addr,pe.mem,prev.length,low,compareSizes (by omega) small] at pt
  refine ⟨t,?_,(((((((Minor.refl s).write ea).write eb).write ec).write ed).write ee).same eg).same et⟩
  by_cases eq : raw.length = n
  · rw [decide_eq_true eq] at pt; rw [ite_eq_left eq]; exact pt
  · rw [decide_eq_false eq] at pt; rw [ite_eq_right eq]; exact pt

end Parsing

end JobChannel.Controller
