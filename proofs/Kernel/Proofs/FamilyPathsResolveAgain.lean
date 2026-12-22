import Kernel.Proofs.FamilyPathsResolveFilter
import Kernel.Proofs.FamilyPathsMkdirTests
import Kernel.Proofs.FamilyFilesResolveEntry
import Kernel.Proofs.FamilyPathsResolveLinkedPlan
import Kernel.Proofs.FamilyPathsSegments

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat)
open Kernel.Proofs.Direct.FsRun (Records)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (SegEnd)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a c d : PlatformState} {k l t : Nat} {i : Fin 16} {s ret : Addr}

theorem ResolveInputs.after (inputs : ResolveInputs w e i a) (hm : restricted w a.cpu.external)
    (res : Resolve.Linked.CallResult w e sig k a s ret l c) (seg : SegEnd w e sig b l c t d)
    (fr : Frame (fun p => Inputs p ∧ ¬ Paths.pathScratch p) c.cpu.external d.cpu.external)
    (st : Resolve.Stack s) (buf : Resolve.Buffer (view a).regs[2])
    (name : Resolve.NameBuf (view a).regs[9]) (out : Resolve.Outputs (view a) s) :
    ResolveInputs w e i d := by
  have total := (resolveSegEnd b inputs.ready.world hm res.original).trans seg
  obtain ⟨y,post,mt⟩ := res.original.result
  have records : Frame Records (view a).ram (view d).ram := by
    refine (post.records st out buf name).trans
      ((mt.mem.mono fun _ hp => hp.input).trans (fr.mono ?_))
    intro p hp
    refine ⟨hp.input,?_⟩
    unfold Records at hp
    unfold Paths.pathScratch Window
    omega
  have tables : Frame BootPT.area (view a).ram (view d).ram := by
    refine (post.frame.mono ?_).trans
      ((mt.mem.mono fun _ hp => Direct.Inputs.tables hp).trans (fr.mono ?_))
    · intro p hp
      have := st.hi
      have := buf.2
      have := name.2
      have := out.dirHi
      have := out.inoHi
      unfold BootPT.area at hp
      unfold Resolve.outside Resolve.scratchSafe Resolve.OutsideCopy Window
      omega
    · intro p hp
      refine ⟨Direct.Inputs.tables hp,?_⟩
      unfold BootPT.area at hp
      unfold Paths.pathScratch Window
      omega
  have layout : Frame Direct.UserMap.layoutArea (view a).ram (view d).ram := by
    apply records.mono
    intro p hp
    unfold Direct.UserMap.layoutArea Window at hp
    unfold Records
    omega
  refine ⟨Paths.pathHighReady inputs.ready total,inputs.layout.frame layout,
    inputs.tree.frame (tables.mono (UserState.pages_area i)),
    fun p hp => total.backing p (inputs.back p hp),inputs.slot,?_,?_⟩
  · have area : Inside Records (fieldAddr i 724) 4 := by
      unfold Inside
      rw [field_nat i (by decide)]
      exact ⟨by omega,by omega,fun _ _ _ => by unfold Records; omega⟩
    change (memLoad (view d).ram (fieldAddr i 724) 32).toNat < 256
    rw [records.load (n := 32) area]
    exact inputs.cwd
  · have inos : Frame Resolve.Inodes (view a).ram (view d).ram := by
      apply records.mono
      intro p hp
      unfold Resolve.Inodes Window at hp
      unfold Records
      omega
    intro p hp
    rw [Resolve.inodes_parent inos hp]
    exact inputs.parents p hp

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
