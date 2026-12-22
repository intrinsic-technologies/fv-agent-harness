import Harness.Proofs.Broker.WipeSites
import Harness.Proofs.Broker.WipeStack

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}
namespace Binary

variable [DataModel σ] {img : ByteArray} {code : Region} {i j n lo hi : Nat}
  {origin a b : X86.State σ} {x y : Word} {d data raw : Bytes} {vs : List Word}
variable {k : Nat} {ra : Word}

def wipePC (n i : Nat) := if i = n then 0x60c else 0x600

structure Wiping (img : ByteArray) (orig : X86.State σ) (x : Word) (n : Nat)
    (vs : List Word) (i : Nat) (s : X86.State σ) : Prop where
  pos : Position img s (wipePC n i) 0 vs
  saved : Keep orig s [0,5]
  atIndex : i < n → gpr s 0 = BitVec.ofNat 64 i
  address : gpr s 7 = x
  length : (gpr s 6).toNat = n

theorem wipingStart (code : wipeCode.found img) (p : Position img s 0x5f1 0 vs)
    (dst : gpr s 7 = x) (len : (gpr s 6).toNat = n) :
    ∃ t, Cursor wipeCode s t (wipePC n 0) ∧ Wiping img s x n vs 0 t := by
  obtain ⟨a,ha,ea⟩ := at5f1 (p.site code).start
  obtain ⟨b,hb,eb,z⟩ := at5f4 ha
  obtain ⟨d,hd,ed⟩ := at5f7 hb
  have guard : (gpr a 6 == 0) = decide (n = 0) := by
    rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq,← BitVec.toNat_inj,ea]
    exact iff_of_eq (congrArg (fun x => x = 0) len)
  have keep : Keep s d [0,5] := by
    intro j off
    simp at off
    rw [ed,eb,ea]
    simp [setReg,off.2]
  rw [z,guard] at hd
  by_cases nil : n = 0
  · have pc : wipePC n 0 = 0x60c := by simp [wipePC,nil]
    rw [decide_eq_true nil] at hd
    rw [pc]
    have current : Position img d (wipePC n 0) 0 vs := by
      rw [pc]; exact p.readOnly hd (keep 4 (by decide))
    exact ⟨d,hd,current,keep,fun h => False.elim (by omega),(keep 7 (by decide)).trans dst,
      by rw [keep 6 (by decide),len]⟩
  rw [decide_eq_false nil] at hd
  obtain ⟨e,he,ee⟩ := at5f9 hd
  obtain ⟨m,hm,em⟩ := at5fb he
  have k : Keep s m [0,5] := by
    intro j off
    have ne : j ≠ 0 := fun eq => off (eq.symm ▸ List.mem_cons_self)
    rw [em,ee]
    simp only [setReg,ne,↓reduceIte]
    exact keep _ off
  have pc : wipePC n 0 = 0x600 := by unfold wipePC; exact ite_eq_right (Ne.symm nil)
  have j : Cursor wipeCode s m (wipePC n 0) := by rw [pc]; exact hm
  exact ⟨m,j,p.readOnly j (k 4 (by decide)),k,fun _ => by rw [em,ee,BitVec.xor_self]; rfl,
    (k 7 (by decide)).trans dst,by rw [k 6 (by decide),len]⟩

end Binary

end JobChannel.Broker.Linked
