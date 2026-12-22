import Kernel.Proofs.ProcessRunTail

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun
open Direct.FsRecovery (Bounded inherited)
open Direct.FsRecovery.Fork (output output_entries output_proc output_frame)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {m n : Ram} {p c : Fin 16} {pid : BitVec 32}

theorem tail_counter (diff : p ≠ c) (small : (cwd m p).toNat < 256)
    (bound : Bounded m p) (bp : Addr) :
    Frame (Window 0x20d1f4 4) m (tailRam m bp p c) := by
  have hi : (cwd (contextRam m p c) p).toNat < 256 := by rw [context_cwd]; exact small
  refine Frame.trans (m' := contextRam m p c) ((context_frame m p c).mono ?_)
    (Frame.trans (m' := filesRam m p c) ((cwd_frame c hi).mono ?_)
      (Frame.trans ((output_frame diff (files_bound c small bound) bp).mono ?_)
        ((published_frame _ c).mono ?_)))
  · intro q h
    unfold Window at h
    unfold outsideContext Window
    constructor <;> omega
  · intro q h
    unfold Window at h
    unfold outsideCwd Window
    refine ⟨?_,?_,?_⟩ <;> omega
  · intro q h
    unfold Window at h
    exact ⟨Direct.FsRecovery.fixed_low c (by omega),.inl (by omega)⟩
  · intro q h
    unfold Window at *
    omega

def keptRecord (c i : Fin 16) (a : Addr) :=
  afterPublish c i a ∧ ¬ Window (0x20d210 + 912*c.val + 724) 52 a

theorem tail_record (diff : p ≠ c) (small : (cwd m p).toNat < 256)
    (bound : Bounded m p) (bp : Addr) (i : Fin 16) :
    Frame (keptRecord c i) m (tailRam m bp p c) := by
  have hi : (cwd (contextRam m p c) p).toNat < 256 := by rw [context_cwd]; exact small
  refine Frame.trans (m' := contextRam m p c) ((context_frame m p c).mono ?_)
    (Frame.trans (m' := filesRam m p c) ((cwd_frame c hi).mono ?_)
      ((tail_fields diff small bound bp i).mono (fun _ h => h.1)))
  · intro q h
    unfold keptRecord afterPublish Window at h
    unfold outsideContext Window
    constructor <;> omega
  · intro q h
    unfold keptRecord afterPublish Window at h
    unfold outsideCwd Window
    refine ⟨?_,?_,?_⟩ <;> omega

theorem tail_other (diff : p ≠ c) (small : (cwd m p).toNat < 256)
    (bound : Bounded m p) (bp : Addr) (i : Fin 16) (ne : i ≠ c) :
    Frame (Window (0x20d210 + 912*i.val) 776) m (tailRam m bp p c) := by
  refine (tail_record diff small bound bp i).mono ?_
  have neq : i.val ≠ c.val := fun h => ne (Fin.ext h)
  intro q h
  refine ⟨⟨h,?_⟩,?_⟩ <;> unfold Window at * <;> omega

theorem ContextWords.frame (h : ContextWords m p c n) {t : Ram}
    (f : Frame (Window (0x20d210 + 912*c.val + 728) 48) n t) :
    ContextWords m p c t := by
  have read (j : Nat) (lo : 728 ≤ j) (hi : j ≤ 768) :
      memLoad t (fieldAddr c j) 64 = memLoad n (fieldAddr c j) 64 := by
    apply f.load
    unfold Inside Window
    rw [field_nat c (by omega)]
    exact ⟨by omega,by omega,fun _ _ _ => by constructor <;> omega⟩
  exact ⟨(read _ (by decide) (by decide)).trans h.root,
    (read _ (by decide) (by decide)).trans h.fs,
    (read 744 (by decide) (by decide)).trans h.start,
    (read 752 (by decide) (by decide)).trans h.cur,
    (read _ (by decide) (by decide)).trans h.pages,
    (read _ (by decide) (by decide)).trans h.clear⟩

theorem tail_context (diff : p ≠ c) (small : (cwd m p).toNat < 256)
    (bound : Bounded m p) (bp : Addr) :
    ContextWords m p c (tailRam m bp p c) := by
  have hi : (cwd (contextRam m p c) p).toNat < 256 := by rw [context_cwd]; exact small
  apply (context_words m p c).frame
  refine Frame.trans (m' := filesRam m p c) ((cwd_frame c hi).mono ?_)
    ((tail_fields diff small bound bp c).mono ?_)
  · intro q h
    unfold Window at h
    unfold outsideCwd Window
    refine ⟨?_,?_,?_⟩ <;> omega
  · intro q h
    unfold Window at h
    unfold afterPublish Window
    refine ⟨⟨?_,?_⟩,?_⟩ <;> omega

theorem tail_entries (diff : p ≠ c) (small : (cwd m p).toNat < 256)
    (bound : Bounded m p) (bp : Addr) (i : Fin 16) (d : Fin 32) :
    Direct.FsRecovery.entry (tailRam m bp p c) i d =
      if i = c then inherited (Direct.FsRecovery.entry m p d)
      else Direct.FsRecovery.entry m i d := by
  have fr : Frame (fdBytes i) (output (filesRam m p c) bp p c) (tailRam m bp p c) := by
    apply (published_frame _ c).mono
    intro q h
    unfold fdBytes Window at h
    unfold Window
    by_cases eq : i.val = c.val <;> omega
  rw [same_entry fr,output_entries diff (files_bound c small bound),
    same_entry (files_fds c p small),same_entry (files_fds c i small)]

end Kernel.Proofs.Direct.SlotModel.ProcessRun
