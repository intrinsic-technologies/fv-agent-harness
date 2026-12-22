import Kernel.Proofs.FsRecoverySysCloseEffect

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.FsRecovery (descriptor_nat same_entry)
open Kernel.Proofs.Direct.FsRecovery.Inode (saved)
open Kernel.Proofs.Direct.FsRun (Balanced Ends RuntimeTables poolWords)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option maxRecDepth 8192
local notation "lm" => KernelLinkMap.pinned

variable {m n : Ram} {i q : Fin 16} {d f : Fin 32} {j : Fin 128}
  {s bp bx dest ksz : Addr} {words nk : Nat} {x y z : View}

def Protected (i : Fin 16) (d : Fin 32) (s : Addr) (j : Fin 128) (a : Addr) :=
  OffCell i d a ∧ (a.toNat + 56 < s.toNat ∨ s.toNat ≤ a.toNat) ∧ PutFixed (s-8-8) j a

theorem Effect.precise (h : Effect m i d s bp bx words n) (st : Room s 56) :
    Frame (Protected i d s (selected m i d)) m n := by
  have := st.three (by decide)
  apply Frame.trans (m' := entryRam m i d s bp)
  · apply Frame.trans (m' := Close.clear m i d)
    · exact (clear_fixed m i d).mono fun _ ha => ha.1
    · intro a ha
      have stack := ha.2.1
      apply (pair_frame st _ _).outside
      simp only [outside_cons,outside_nil]
      omega
  · exact (h.put.frame (nested st)).mono fun _ ha => ha.2.2

theorem Effect.frame (h : Effect m i d s bp bx words n) (st : Room s 56) :
    Frame (Close.Fixed i s 56) m n := by
  apply (h.precise st).mono
  rintro a ⟨stack,off,files,rest⟩
  have := st.three (by decide)
  refine ⟨?_,stack,by omega,files _,rest⟩
  unfold OffCell
  rw [descriptor_nat]
  unfold OutsideTable at off
  omega

theorem Effect.stack (h : Effect m i d s bp bx words n) (st : Room s 56) :
    Frame (fun p => s.toNat ≤ p.toNat) m n :=
  (h.frame st).mono fun _ ha => fixed_high st ha

theorem Effect.low (h : Effect m i d s bp bx words n) (st : Room s 56) :
    Frame (fun p => p.toNat < 0x20d210) m n :=
  (h.frame st).mono fun _ ha => fixed_low st (.inl (by omega)) (by omega)

theorem Effect.savedWords (h : Effect m i d s bp bx words n) (st : Room s 56) :
    memLoad n (s-8) 64 = bp ∧ memLoad n s 64 = memLoad m s 64 := by
  have := st.three (by decide)
  have lo := st.1
  have hi := st.2
  constructor
  · apply Eq.trans _ (pair_words st (Close.clear m i d) bp).1
    apply (h.put.frame (nested st)).load
    refine ⟨by omega,by omega,fun a _ _ => ?_⟩
    exact ⟨.inr (by omega),.inr (by omega),.inr (by omega),fun _ => .inr (by omega)⟩
  · apply (h.stack st).load
    exact ⟨by omega,by omega,fun _ ha _ => ha⟩

theorem Effect.runtime {w : Kernel.Spec.World.InitialWorld}
    (h : Effect m i d s bp bx poolWords n) (st : Room s 56)
    (rt : RuntimeTables w m) : RuntimeTables w n := by
  have v := h.valid st (runtime_valid rt)
  have fr := h.workFrame st
  have base : poolBase n = poolBase m := by
    unfold poolBase
    apply (h.low st).load
    refine ⟨by decide,by decide,fun p _ hi => ?_⟩
    change p.toNat < 0x20d000 + 8 at hi
    omega
  exact ⟨⟨v.inv,h.secret st rt.boot.key,rt.boot.work.frame fr.index,base.trans rt.boot.pool⟩,
    rt.dir.frame (fr.work (by rw [rt.dir.nlink]; decide)),v.tables,v.bal,h.ends st rt.ends⟩

end Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose
