import Kernel.Proofs.FamilyPathsMkdirTests
import Kernel.Proofs.FamilyPathsAllocation
import Kernel.Proofs.RunGuardFreshEndAt
import Kernel.Proofs.NicAdminGetcwdSegEnd

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.Direct.FsRun (Records RuntimeTables SameChannels records_of_files)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (BodyKeep SegEnd EndAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {m n t : Ram} {rs : Regs} {x y : View} {r : Addr}

structure PathEffect (m n : Ram) : Prop where
  keep : Frame (fun p => Inputs p ∧ BodyKeep p) m n
  files : Frame Registry.fileBytes m n
  tables : ∀ {w : InitialWorld}, RuntimeTables w m → RuntimeTables w n

theorem PathEffect.trans (a : PathEffect m n) (b : PathEffect n t) : PathEffect m t :=
  ⟨a.keep.trans b.keep,a.files.trans b.files,fun rt => b.tables (a.tables rt)⟩

theorem PathEffect.scratch (fr : Frame (fun p => Inputs p ∧ ¬ pathScratch p) m n) :
    PathEffect m n := by
  have records : Frame Records m n := by
    refine fr.mono ?_
    intro p hp
    refine ⟨hp.input,?_⟩
    unfold pathScratch Window
    unfold Records at hp
    omega
  refine ⟨fr.mono ?_,records.mono (fun _ hp => records_of_files hp),fun rt => rt.frame records⟩
  intro p hp
  obtain ⟨read,keep⟩ := hp
  refine ⟨read,?_⟩
  unfold BodyKeep BootPT.area at keep
  unfold pathScratch Window
  omega

theorem PathEffect.inputs (fr : Frame Inputs m n) : PathEffect m n :=
  .scratch (fr.mono fun _ hp => hp.1)

structure PathResult (rs : Regs) (m : Ram) (x : View) : Prop where
  pc : x.pc = 0x200cae
  sp : x.regs[4] = 0x123ff20
  bx : x.regs[3] = rs[3]
  stride : x.regs[15] = rs[15]
  value : x.regs[0] ≠ 0x4000000000000000
  effect : PathEffect m x.ram

theorem PathReturn.result (h : PathReturn rs r n x) (nb : r ≠ 0x4000000000000000)
    (effect : PathEffect m n) : PathResult rs m x :=
  ⟨h.pc,h.sp,h.bx,h.stride,by rw [h.value]; exact nb,by rw [h.ram]; exact effect⟩

theorem PathResult.before (h : PathResult rs n x) (effect : PathEffect m n) :
    PathResult rs m x :=
  ⟨h.pc,h.sp,h.bx,h.stride,h.value,effect.trans h.effect⟩

theorem PathResult.actual (h : PathResult rs m x) (mt : Matches x y) : PathResult rs m y :=
  ⟨mt.pc.trans h.pc,by rw [mt.regs]; exact h.sp,by rw [mt.regs]; exact h.bx,
    by rw [mt.regs]; exact h.stride,by rw [mt.regs]; exact h.value,h.effect.trans (.inputs mt.mem)⟩

variable [Kernel.Proofs.NetworkConfig]

theorem PathResult.endAt {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {base a c : PlatformState} {k l : Nat}
    (h : PathResult (view a).regs (view a).ram (view c)) (seg : SegEnd w e sig base k a l c) :
    EndAt w e sig base k a l c :=
  ⟨seg.body,seg.ready,seg.kernel,seg.kept,seg.data,seg.backing,seg.tables,seg.memory,seg.prior,
    seg.mx,h.pc,h.sp,h.bx,h.stride,h.effect.keep,h.effect.tables,SameChannels.of_files h.effect.files⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths
