import Kernel.Proofs.KeyWipeHandoffRegister
import Kernel.Proofs.KeyWipeBridgeCopy
import Kernel.Proofs.KeyWipeBridgeXor

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.KeyHandoff
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.PageTable (privatePage)
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {w w' : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {online : Bool}
variable {a b b' c d x y z : PlatformState} {i j j' k m n : Nat} {o r : StepObs}

open EntryRestore EntryRestore.Rep

structure EraseGate (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (online : Bool) (i : Nat) (a : PlatformState) : Prop where
  ready : Live.Ready w e a
  cur : Wipe.Cursor .boot 0 a
  segments : UserInstr.Segments a.cpu
  state : traceWith e sig b i = a
  preUser : Console.PreUser (traceWith e sig b) i
  service : Registry.ServiceInput a.cpu.external
  image : ramReadBytes a.cpu.external privatePage.base 4096 =
    startPage w.deviceMac online
  status : Console.OnlineStatus (traceWith e sig b) (obsWith e sig b) i online
  initial : RoleLoader.Initial w a.cpu.external
  prior : Registry.PC.Before (traceWith e sig b) i
  journals : Journals e sig b i
  sp : a.cpu.GPR[4] = 0x123ffc8
  ret : memLoad a.cpu.external 0x123ffc8 64 = 0x20815d

theorem EraseGate.caller (h : EraseGate w e sig b online i a)
    (path : Span e sig (Wipe.Checked w e sig .boot) i a j c)
    (done : Wipe.Exit w e .boot a c) : WipeCaller w e sig b online j c := by
  have hw := h.ready.cpu.world
  have cov : CoveredPrefix e sig b i := fun k less gap => h.preUser k less (gap_at_user gap)
  obtain ⟨_,state,atK⟩ := path.traced h.state cov
  have cpu := path.fold (fun _ t => WipeCpu a.cpu t.cpu) (.refl _)
    (fun _ _ _ _ old _ step => old.trans (.erase step))
  have prior := h.prior.through (P := Wipe.Checked w e sig .boot) h.state cov
    (path.map fun _ _ _ _ _ chk => ⟨chk,chk.skip⟩)
  have journal := h.journals.span h.state path fun chk _ => Clean.offStack
    fun ordinary p v hit => chk.offStack ordinary p v hit
  have handoff : Span e sig (HandoffStep e sig) i a j c :=
    path.map fun _ _ _ _ edge chk => .rep chk edge
  have status := Registry.online_through h.status h.state cov h.ready.dma handoff
    (fun _ _ _ _ chk => ⟨chk.quiet.2.2,chk.register⟩) done.flag
  have initial := h.initial.frame (done.keep.mono (fun p hp =>
    ⟨by rw [Wipe.boot_area]; unfold RoleLoader.InitialBytes at hp; omega,
      RoleLoader.InitialBytes.stable hw hp⟩))
  refine ⟨done.ready,done.root,h.segments.transfer cpu.ds cpu.es cpu.fs cpu.gs,state,
    h.preUser.through ?_,h.service.wipe done,.wipe done h.image,status,initial,prior,journal,?_,
    (done.workspace.load (n := 64) (a := 0x123ffc8) (by direct_bounds)).trans h.ret⟩
  · intro k lo hi
    rw [(atK k lo hi).ring]
    decide
  · rw [done.regs,Wipe.update,Vector.getElem_set_ne _ _ (by decide),
      Vector.getElem_set_ne _ _ (by decide)]
    exact h.sp

theorem EraseGate.plan (h : EraseGate w e sig b online i a) (he : EnvValid c6iMetalLayout e) :
    Resume.PlanCost e sig (Wipe.Checked w e sig .boot) 2048 i a
      (XorGate w e sig b online 0x208c33) := by
  have run := Wipe.plan (k := i) (sig := sig) he h.ready h.cur
  apply run.history.weaken
  rintro j c ⟨path,_,done,_⟩
  exact ⟨h.caller path done,done.ip⟩

theorem EraseGate.toRestoreChecked (h : EraseGate w e sig b online i a)
    (he : EnvValid c6iMetalLayout e) :
    Resume.PlanCost e sig (WipeKernel e sig) 2149 i a (WipeRestore w e sig b) := by
  have start := (h.plan he).map (Q := WipeKernel e sig) (fun _ _ _ _ _ chk =>
    ⟨Clean.offStack (fun ordinary p v hit => chk.offStack ordinary p v hit),chk.ring⟩)
  exact start.bind (m := 101) fun post => post.toRestoreChecked he

end Kernel.Proofs.Direct.KeyHandoff
