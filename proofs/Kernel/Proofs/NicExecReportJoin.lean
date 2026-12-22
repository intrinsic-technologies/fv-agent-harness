import Kernel.Proofs.NicExecRetry
import Kernel.Proofs.NicExecReport
import Kernel.Proofs.NicExecResponse

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b₀ a b c : PlatformState} {i j k : Nat} {r s : Regs} {v : BitVec 32} {on : Bool}

structure AtReport (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b₀ b : PlatformState) (r : Regs) (on : Bool) (v : BitVec 32)
    (j : Nat) (c : PlatformState) : Prop where
  live : Live.Ready w e c
  pc : c.cpu.RIP = 0x20a130
  sp : c.cpu.GPR[4] = 0x123fe88
  ret : memLoad c.cpu.external 0x123fe88 64 = 0x208f12
  code : memLoad c.cpu.external 0x62a9dc 32 = v
  count : (ramReadU16 c.cpu.external KernelLinkMap.pinned.adminCountAddr).toNat ≤ 11
  status : Console.OnlineStatus (traceWith e sig b₀) (obsWith e sig b₀) j on
  before : EgressRun.BeforeTx e sig b₀ j c
  saved : Saved r c.cpu.external
  frame : Frame (Preserved w) b.cpu.external c.cpu.external

theorem ReportEntry.finish (out : ReportEntry w e a v c) (hb : Booted pin w e b₀)
    (pre : EgressRun.BeforeTx e sig b₀ i a)
    (path : Span e sig (Guarded w e sig) i a j c)
    (status : Console.OnlineStatus (traceWith e sig b₀) (obsWith e sig b₀) j on)
    (saved : Saved r a.cpu.external) (bound : (memLoad a.cpu.external 0x62a9e0 16).toNat ≤ 11)
    (frame : Frame (Preserved w) b.cpu.external a.cpu.external) :
    AtReport w e sig b₀ b r on v j c := by
  refine ⟨out.live,out.pc,out.sp,out.ret,out.code,out.countBound bound,status,
    pre.span hb (path.map fun _ _ _ _ _ q => q.1.noTx),out.saved saved,frame.trans ?_⟩
  apply out.frame.mono
  intro p hp
  refine ⟨hp.1,?_⟩
  unfold Preserved Window at hp
  unfold ReportOutside Window
  omega

theorem AtExit.workspace (out : AtExit w e sig i b j c) :
    Frame Workspace b.cpu.external c.cpu.external :=
  out.frame.mono fun _ hp => protectedOfWorkspace out.ready.cpu.world hp

theorem AtExit.report (out : AtExit w e sig i b j a)
    (he : EnvValid c6iMetalLayout e) (hb : Booted pin w e b₀)
    (pre : EgressRun.BeforeTx e sig b₀ i b) (sp : b.cpu.GPR[4] = 0x123fe70)
    (stop : StopSaved s b.cpu.external) (down : memLoad b.cpu.external 0x62a9d8 32 = 0)
    (saved : Saved r b.cpu.external) (bound : (memLoad b.cpu.external 0x62a9e0 16).toNat ≤ 11) :
    Resume.PlanCost e sig (Guarded w e sig) 5 j a
      (AtReport w e sig b₀ b r false (memLoad b.cpu.external 0x62a9dc 32)) := by
  have fr := out.workspace
  have restore := stop.frame (fr.mono (by
    intro p hp
    unfold Window at hp
    unfold Workspace
    omega))
  have saved' := saved.frame (fr.mono (by
    intro p hp
    unfold Window at hp
    unfold Workspace
    omega))
  have atA := pre.span hb out.noTx
  have off := (fr.load (a := 0x62a9d8) (n := 32) (by direct_guard [])).trans down
  have count := fr.load (a := 0x62a9e0) (n := 16) (by direct_guard [])
  have code := fr.load (a := 0x62a9dc) (n := 32) (by direct_guard [])
  have stack : a.cpu.GPR[4] = 0x123fe70 := by rw [out.regs,sp]
  have cert := reportDown (x := view a) out.pc stack restore
  have plan := reportStatus he out.ready.toReady cert (statusOff atA.state off) atA.state atA.cover
  refine plan.history.weaken ?_
  rintro k c ⟨path,_,entry,active⟩
  have entry' : ReportEntry w e a (memLoad a.cpu.external 0x62a9dc 32) c := entry
  rw [code] at entry'
  exact entry'.finish hb atA path active saved' (by rw [count]; exact bound)
    (out.frame.mono fun _ hp => ⟨hp.1,hp.2.1⟩)

end Kernel.Proofs.Direct.NicExec
