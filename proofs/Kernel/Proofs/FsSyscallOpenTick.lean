import Kernel.Proofs.FsSyscallPipe2Seg
import Kernel.Proofs.RunGuardFreshTyped
import Kernel.Proofs.AssemblyPhysicalLeaf
import Kernel.Proofs.FamilyFilesResolveEnd
import Kernel.Proofs.FamilyPathsResolveRxCheck

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseP ReleaseAll)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (Tick TickOf SegEnd HistKept)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c h : PlatformState} {k l n : Nat} {x : View} {Q : View → Prop} {o : StepObs} {B : Check}

def OpenStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun t u v obs => Direct.NetRun.DenialVisit.Leaf HistKept w e sig t u v obs ∨
    Direct.NetRun.DenialVisit.Leaf ReleaseAll w e sig t u v obs ∨ Resolve.CallTickX w e sig t u v obs

abbrev OpenTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) :=
  TickOf (OpenStep w e sig) w e sig b

omit [Kernel.Proofs.NetworkConfig] in
theorem release_input (q : Addr) (h : Direct.NetRun.DenialVisit.Widen ReleaseAll q) : Inputs q :=
  Direct.NetRun.DenialVisit.Widen.input (fun _ hp => FsRecovery.Close.ReleaseP.input hp) q h

theorem leafPark (hw : valid w) (s : Direct.NetRun.DenialVisit.Leaf ReleaseAll w e sig k a c o) :
    RunGuardCold.StrongParkTick w e sig b k a c o := by
  have st := Assembly.Slice.StrongTick.avoid s.1 (fun q hq => Direct.NetRun.DenialVisit.Widen.roles q hq) b
  have cpu := (Direct.NetRun.DenialVisit.Leaf.checked (b := b) hw s).2
  have roles : Direct.ProcessRun.RoleStep a c :=
    Direct.ProcessRun.RoleStep.frame (s.1.1.frame.mono fun q hq => Direct.NetRun.DenialVisit.Widen.roles q hq)
  have chan : FsRun.ChannelEdge a c := by
    refine ⟨s.1.2,fun p => ?_⟩
    have area := RunGuardCold.Fresh.pipe2_used_inside (U := fun _ => True) p trivial
    exact LoaderSpan.word32 (s.1.1.frame.mono fun q hq =>
      Or.inl (show ReleaseAll q from Or.inr hq)) _ (fun j hj => area.byte j hj)
  exact ⟨⟨st.1.1,st.1.2,roles,s.1.2,cpu,chan⟩,st.2⟩

theorem leafTick (hw : valid w) (s : Direct.NetRun.DenialVisit.Leaf ReleaseAll w e sig k a c o) : Tick w e sig b k a c o :=
  .inr (.inr (leafPark hw s))

theorem segOfLeaves (hw : valid w)
    (span : Span e sig (Direct.NetRun.DenialVisit.Leaf ReleaseAll w e sig) l h n c)
    (start : SlotModel.Ready w e h) (finish : SlotModel.Ready w e c)
    (kc : SlotModel.KernelState c) (kp : SlotModel.Kept h c) (dk : SlotModel.DataKept h c) :
    SegEnd w e sig b l h n c := by
  have steps : Span e sig (SlotModel.KernelChecked w e sig) l h n c :=
    span.map fun _ _ _ _ _ s => s.1.1.kernel
  have mxC : c.cpu.MXCSR = h.cpu.MXCSR :=
    span.fold (fun _ z => z.cpu.MXCSR = h.cpu.MXCSR) rfl fun _ _ _ _ prev _ s => s.1.1.mxcsr.trans prev
  have back : Direct.HighCert.Backing h.cpu.external c.cpu.external :=
    span.fold (fun _ z => Direct.HighCert.Backing h.cpu.external z.cpu.external) (fun _ hp => hp)
      fun _ _ _ _ prev edge s p hp =>
        SlotModel.HighCert.replayPresent edge s.1.1.kernel.replays p (prev p hp)
  exact ⟨span.map fun _ _ _ _ _ s => leafTick hw s,finish,kc,kp,dk,back,
    UserRun.TableFrame.block steps,
    fun old => SlotModel.KernelChecked.memory steps start finish kp old,
    fun old => old.block steps,fun v => by rw [mxC]; exact v⟩

theorem followRelease (base : PlatformState) (handler : KernelHandler w e sig)
    (rd : SlotModel.Ready w e a) (kc : SlotModel.KernelState a)
    (sub : ∀ {t u v obs}, Direct.NetRun.DenialVisit.Leaf ReleaseAll w e sig t u v obs → B t u v obs)
    (proof : Direct.NetRun.DenialVisit.LeafCert ReleaseAll n x Q) (mt : Matches x (view a)) :
    Resume.PlanCost e sig (TickOf B w e sig base) n k a (fun l c =>
      SegEnd w e sig base k a l c ∧ ∃ z, Q z ∧ Matches z (view c)) := by
  have hw := rd.world
  have path := Registry.PC.Avoid.followOther (i := k) release_input handler rd kc proof mt
  refine (path.history.map (Q := TickOf B w e sig base) ?_).weaken ?_
  · intro t u v obs _ hit
    exact .inr (.inr ⟨sub hit,leafPark hw hit⟩)
  · rintro l c ⟨span,_,post,seg,keep,data,_,result⟩
    exact ⟨segOfLeaves hw span rd post seg keep data,result⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
