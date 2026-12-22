import Harness.Proofs.Controller.ParseIdLocals
import Harness.Proofs.Controller.ParseDistinctSites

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

def Minor (s t : X86.State σ) : Prop := Keep s t [2,8,12]

section
omit [Bindings] translation events [MemoryModel σ] [DataModel σ]

theorem Minor.refl (s : X86.State σ) : Minor s s := fun _ _ => rfl

theorem Minor.same (h : Minor s t) (e : gpr u = gpr t) : Minor s u :=
  fun j free => by rw [e]; exact h j free

theorem Minor.write (h : Minor s t) {r : Reg} (e : gpr u = setReg (gpr t) r v)
    (ok : r ∈ ([2,8,12] : List Reg) := by decide) : Minor s u := by
  intro j free
  have ne : j ≠ r := fun eq => free (eq.symm ▸ ok)
  rw [e]; simp only [setReg,ne,↓reduceIte]
  exact h j free

theorem Minor.then (h : Minor s t) (j : Minor t u) : Minor s u :=
  fun r free => (j r free).trans (h r free)

theorem Minor.quiet (h : Minor s t) : Quiet s t := by
  intro r free
  apply h
  intro hit
  apply free
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl <;> decide

theorem indexAddr (x : Word) (i : Nat) : x + (word i <<< 0) + 0 = bump x i := by
  rw [BitVec.shiftLeft_zero,plus_zero]; rfl

theorem eqBytes (x y : UInt8) : (x.toBitVec == y.toBitVec) = decide (x = y) := by
  by_cases eq : x = y
  · rw [eq]; simp
  · rw [decide_eq_false eq]
    exact beq_eq_false_iff_ne.mpr (fun h => eq (UInt8.toBitVec_inj.mp h))
end

structure Comparing (s : X86.State σ) (current previous : Bytes) (i : Nat) : Prop where
  fresh : ByteSource s (gpr s 9) current
  old : ByteSource s (gpr s 10) previous
  len : gpr s 6 = word current.length
  pos : gpr s 2 = word i

theorem compareBytes (pc : Site parseCode s 0x6c0) (r : Comparing s d raw i)
    (l : i < d.length) (k : i < raw.length) :
    ∃ t, Compiled.Cursor parseCode s t (if d[i] = raw[i] then 0x6cb else 0x684) ∧
      Minor s t ∧ gpr t 2 = word i := by
  obtain ⟨a,pa,ea⟩ := at6c0 (Compiled.start pc)
    (by rw [r.pos,indexAddr]; exact r.fresh.read i l)
  rw [r.pos,indexAddr,resident8 r.fresh.data i l] at ea
  have addr : gpr a 10 + (gpr a 2 <<< 0) + 0 = bump (gpr s 10) i := by
    rw [ea]
    change gpr s 10 + (gpr s 2 <<< 0) + 0 = _
    rw [r.pos,indexAddr]
  obtain ⟨b,pb,eb,fb⟩ := at6c5 pa
    (by rw [addr]; exact (Binary.Change.still (lo := 0) (hi := 0) pa.mem).read (r.old.read i k))
  obtain ⟨t,pt,et⟩ := at6c9 pb
  have digit : octet a 8 = d[i].toBitVec := by rw [octet,ea]; exact octet_wide _
  rw [fb,digit,addr,pa.mem,resident8 r.old.data i k,eqBytes] at pt
  refine ⟨t,?_,(((Minor.refl s).write ea).same eb).same et,by rw [et,eb,ea]; exact r.pos⟩
  by_cases eq : d[i] = raw[i]
  · rw [decide_eq_true eq] at pt
    rw [ite_eq_left eq]; exact pt
  · rw [decide_eq_false eq] at pt
    rw [ite_eq_right eq]; exact pt

end Parsing

end JobChannel.Controller
