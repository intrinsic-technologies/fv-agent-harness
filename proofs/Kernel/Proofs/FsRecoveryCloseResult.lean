import Kernel.Proofs.FsRecoveryCloseSweep
import Kernel.Proofs.FsRecoveryCloseStack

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

open Kernel.Proofs.Direct.FsRecovery (file_refs)
variable {r14 : Addr}

theorem saved_three_high (st : Room s 72) : 0x629300 ≤ (s-8-8-8).toNat := by
  have := st.three (by decide)
  unfold Room at st
  omega

theorem saved_three_regions (st : Room s 72) :
    ∀ r ∈ ([⟨(s-8-8-8).toNat,24⟩] : List Prelude.MemoryRegion), 0x629300 ≤ r.start := by
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  exact saved_three_high st

theorem saved_three_low (st : Room s 72) (m : Ram) (bp r14 bx : Addr) :
    Frame (fun a => a.toNat < 0x629300) m (save3 m s bp r14 bx) := by
  intro a ha
  have := saved_three_high st
  apply (save3_frame st (by decide) m bp r14 bx).outside
  simp only [outside_cons,outside_nil]
  omega

theorem saved_three_entries (st : Room s 72) (m : Ram) (bp r14 bx : Addr) :
    Frame BelowFiles m (save3 m s bp r14 bx) :=
  (saved_three_low st m bp r14 bx).mono fun _ h => by unfold BelowFiles at h; omega

theorem saved_three_objects (st : Room s 72) (m : Ram) (bp r14 bx : Addr) :
    Frame ObjectArea m (save3 m s bp r14 bx) :=
  (saved_three_low st m bp r14 bx).mono fun _ h => by unfold ObjectArea at h; omega

theorem Valid.save (v : Valid words m) (st : Room s 72) (bp r14 bx : Addr) :
    Valid words (save3 m s bp r14 bx) := by
  have f := save3_frame st (by decide) m bp r14 bx
  have high := saved_three_regions st
  refine ⟨(tables_high f (fun r hr => Nat.le_trans (by decide) (high r hr))).1 v.tables,?_,
    v.inv.frame_high f high⟩
  apply v.bal.frame
  · intro q d
    exact (same_entry (low_entry (saved_three_entries st m bp r14 bx) q d)).1.symm
  · intro j
    apply UInt32.toNat_inj.mp
    rw [← file_refs,← file_refs,same_file (saved_three_objects st m bp r14 bx)]

structure Result (m : Ram) (execOnly : Bool) (s bp r14 bx : Addr)
    (i : Fin 16) (words : Nat) (n : Ram) : Prop where
  sweep : Sweep (save3 m s bp r14 bx) execOnly (s-8-8-8) (s-8) i words 32 n

theorem Result.frame (h : Result m execOnly s bp r14 bx i words n) (st : Room s 72) :
    Frame (Fixed i s 72) m n := by
  have := st.three (by decide)
  apply Frame.trans (m' := save3 m s bp r14 bx)
  · intro a ha
    have stack := ha.1
    apply (save3_frame st (by decide) m bp r14 bx).outside
    simp only [outside_cons,outside_nil]
    omega
  · apply (h.sweep.frame st.loop).mono
    intro a ha
    exact ⟨by have stack := ha.1; omega,ha.2⟩

theorem Result.savedWords (h : Result m execOnly s bp r14 bx i words n) (st : Room s 72) :
    memLoad n (s-8) 64 = bp ∧ memLoad n (s-8-8) 64 = r14 ∧
    memLoad n (s-8-8-8) 64 = bx ∧ memLoad n s 64 = memLoad m s 64 := by
  have high := saved_three_high st
  have above (p : Addr) (lo : (s-8-8-8).toNat ≤ p.toNat) (hi : p.toNat + 8 ≤ 0x1240000) :
      memLoad n p 64 = memLoad (save3 m s bp r14 bx) p 64 := by
    apply (h.sweep.frame st.loop).load
    exact ⟨by omega,by omega,fun _ _ _ => fixed_high st.loop (by omega)⟩
  have := st.three (by decide)
  have bound := st.2
  rw [above (s-8) (by omega) (by omega),above (s-8-8) (by omega) (by omega),
    above (s-8-8-8) (by omega) (by omega),above s (by omega) (by omega)]
  exact save3_words st (by decide) m bp r14 bx

theorem Result.valid (h : Result m execOnly s bp r14 bx i words n) (st : Room s 72)
    (v : Valid words m) : Valid words n :=
  h.sweep.valid st.loop (v.save st bp r14 bx)

theorem Result.ends (h : Result m execOnly s bp r14 bx i words n) (st : Room s 72)
    (ends : Ends m) : Ends n :=
  h.sweep.ends st.loop (keep_ends (saved_three_objects st m bp r14 bx) ends)

theorem Result.secret (h : Result m execOnly s bp r14 bx i words n) (st : Room s 72)
    (sec : SecretInv nk ksz m) : SecretInv nk ksz n := by
  exact h.sweep.secret st.loop (sec.frame_high (save3_frame st (by decide) _ _ _ _) (saved_three_regions st))

theorem Result.workFrame (h : Result m execOnly s bp r14 bx i words n) (st : Room s 72) :
    WorkFrame m n :=
  (WorkFrame.off (save3_frame st (by decide) m bp r14 bx) (.inr (saved_three_high st))).trans
    (h.sweep.workFrame st.loop)

theorem Result.survivors (h : Result m execOnly s bp r14 bx i words n) (st : Room s 72) :
    Survivors m n :=
  (Survivors.of_frame (saved_three_objects st m bp r14 bx)).trans (h.sweep.survivors st.loop)

theorem Result.other (h : Result m execOnly s bp r14 bx i words n) (st : Room s 72)
    (ne : q ≠ i) (d : Fin 32) : Direct.FsRecovery.entry n q d = Direct.FsRecovery.entry m q d :=
  (h.sweep.pending st.loop (.inl ne)).trans (low_entry (saved_three_entries st m bp r14 bx) q d)

theorem Result.outcome (h : Result m execOnly s bp r14 bx i words n) (st : Room s 72)
    (d : Fin 32) : Outcome m n execOnly i d :=
  (h.sweep.outcome st.loop d.isLt).before (low_entry (saved_three_entries st m bp r14 bx) i d)

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
