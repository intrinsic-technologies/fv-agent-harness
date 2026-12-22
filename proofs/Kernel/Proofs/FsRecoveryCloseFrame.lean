import Kernel.Proofs.FsRecoveryCloseEffect

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.FsRecovery (descriptor_nat descriptor_reads entry_flag same_entry)
open Kernel.Proofs.Direct.FsRecovery.Inode (saved saved_frame saved_high)
open Kernel.Proofs.Direct.FsRun (Balanced Ends)
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option maxRecDepth 8192
local notation "lm" => KernelLinkMap.pinned

variable {m n r : Ram} {execOnly : Bool} {i q : Fin 16} {d f : Fin 32} {j : Fin 128}
  {s bp bx dest ksz : Addr} {words k nk : Nat}

def OutsideTable (i : Fin 16) (a : Addr) :=
  a.toNat < 0x20d210 + 912*i.val + 776 ∨ 0x20d210 + 912*i.val + 904 ≤ a.toNat

def Fixed (i : Fin 16) (s : Addr) (depth : Nat) (a : Addr) :=
  (a.toNat + depth < s.toNat ∨ s.toNat ≤ a.toNat) ∧ OutsideTable i a ∧
  (∀ j : Fin 128, a.toNat < 0x211d60 + 24*j.val ∨ 0x211d60 + 24*j.val + 8 ≤ a.toNat) ∧
  (a.toNat < 0x222ae0 ∨ 0x629300 ≤ a.toNat) ∧
  ∀ p : Fin 16, a.toNat < 0x212960 + 4120*p.val ∨ 0x212960 + 4120*p.val + 20 ≤ a.toNat

theorem fixed_high {a : Addr} (st : Room s k) (above : s.toNat ≤ a.toNat) :
    Fixed i s k a := by
  unfold Room at st
  exact ⟨.inr above,.inr (by omega),fun _ => .inr (by omega),.inr (by omega),
    fun _ => .inr (by omega)⟩

theorem fixed_low {a : Addr} (st : Room s k) (off : OutsideTable i a)
    (low : a.toNat < 0x211d60) : Fixed i s k a := by
  unfold Room at st
  exact ⟨.inl (by omega),off,fun _ => .inl (by omega),.inl (by omega),fun _ => .inl (by omega)⟩

theorem clear_table (m : Ram) (i : Fin 16) (d : Fin 32) :
    Frame (OutsideTable i) m (clear m i d) := by
  apply (clear_fixed m i d).mono
  intro a ha
  unfold OutsideTable at ha
  unfold OffCell
  rw [descriptor_nat]
  omega

theorem nested_fixed (st : Room s 48) (m : Ram) (dest : Addr) (i : Fin 16) :
    Frame (Fixed i s 48) m (saved m s dest) := by
  intro a ha
  have bound := ha.1
  have := (st.inode (by decide)).prev
  apply (saved_frame (st.inode (by decide)) m dest).outside
  simp only [outside_cons,outside_nil]
  unfold Room at st
  omega

theorem CellEffect.frame (h : CellEffect m execOnly s bp i d words n) (st : Room s 48) :
    Frame (Fixed i s 48) m n := by
  have first : Frame (Fixed i s 48) m (clear m i d) :=
    (clear_table m i d).mono fun _ ha => ha.2.1
  cases h with
  | kept _ => exact .refl _
  | empty _ _ => exact first
  | put _ _ effect =>
    apply (first.trans (nested_fixed st _ (backPc execOnly) i)).trans
    apply (effect.frame (Room.next (n := 40) st)).mono
    intro a ha
    have := (st.inode (by decide)).prev
    obtain ⟨stack,_,files,rest⟩ := ha
    unfold Room at st
    exact ⟨by omega,files _,rest⟩

def Survivors (m n : Ram) : Prop :=
  ∀ j : Fin 128, (openFile n j).refs ≠ 0 →
    (openFile m j).refs ≠ 0 ∧ (openFile n j).kind = (openFile m j).kind ∧
    (openFile n j).obj = (openFile m j).obj

theorem Survivors.refl (m : Ram) : Survivors m m := fun _ live => ⟨live,rfl,rfl⟩

theorem Survivors.trans (h : Survivors m n) (g : Survivors n r) : Survivors m r := by
  intro j live
  obtain ⟨nz,kind,obj⟩ := g j live
  obtain ⟨old,kind',obj'⟩ := h j nz
  exact ⟨old,kind.trans kind',obj.trans obj'⟩

theorem Survivors.of_frame (h : Frame ObjectArea m n) : Survivors m n := by
  intro j live
  rw [same_file h] at live ⊢
  exact ⟨live,rfl,rfl⟩

theorem CellEffect.survivors (h : CellEffect m execOnly s bp i d words n) (st : Room s 48) :
    Survivors m n := by
  cases h with
  | kept _ => exact .refl _
  | empty _ _ => exact .of_frame (clear_objects m i d)
  | put _ _ effect =>
    apply (Survivors.of_frame (putEntry_objects st m i d (backPc execOnly))).trans
    exact fun _ nz => effect.survivor (Room.next (n := 40) st) nz

theorem CellEffect.other (h : CellEffect m execOnly s bp i d words n) (st : Room s 48)
    (ne : q ≠ i ∨ f ≠ d) : Direct.FsRecovery.entry n q f = Direct.FsRecovery.entry m q f := by
  cases h with
  | kept _ => rfl
  | empty _ _ => exact entry_other (clear_fixed m i d) ne
  | put _ _ effect =>
    exact cleared_other ((saved_low st _ _).trans (effect.low (Room.next (n := 40) st))) ne

def Outcome (m n : Ram) (execOnly : Bool) (i : Fin 16) (d : Fin 32) : Prop :=
  if skip execOnly m i d then Direct.FsRecovery.entry n i d = Direct.FsRecovery.entry m i d
  else handle n i d = 0 ∧ flags n i d = 0

theorem entry_flags (eq : Direct.FsRecovery.entry n i d = Direct.FsRecovery.entry m i d) :
    flags n i d = flags m i d := by
  unfold flags
  rw [← entry_flag,← entry_flag,eq]

theorem entry_handle (eq : Direct.FsRecovery.entry n i d = Direct.FsRecovery.entry m i d) :
    handle n i d = handle m i d := by
  unfold handle
  rw [(descriptor_reads n i d).1,(descriptor_reads m i d).1,(same_entry eq).1]

theorem Outcome.before (h : Outcome n r execOnly i d)
    (eq : Direct.FsRecovery.entry n i d = Direct.FsRecovery.entry m i d) :
    Outcome m r execOnly i d := by
  have sk : skip execOnly n i d ↔ skip execOnly m i d := by
    unfold skip
    rw [entry_flags eq]
  simpa only [Outcome,sk,eq] using h

theorem Outcome.after (h : Outcome m n execOnly i d)
    (eq : Direct.FsRecovery.entry r i d = Direct.FsRecovery.entry n i d) :
    Outcome m r execOnly i d := by
  unfold Outcome at h ⊢
  rw [eq,entry_flags eq,entry_handle eq]
  exact h

theorem CellEffect.outcome (h : CellEffect m execOnly s bp i d words n) (st : Room s 48) :
    Outcome m n execOnly i d := by
  unfold Outcome
  cases h with
  | kept test => rw [ite_eq_left test]
  | empty test _ => rw [ite_eq_right test]; exact clear_zero m i d
  | put test _ effect =>
    have low : Frame BelowFiles (clear m i d) _ :=
      (saved_low st _ _).trans (effect.low (Room.next (n := 40) st))
    rw [ite_eq_right test,low_handle low,low_flags low]
    exact clear_zero m i d

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
