import Kernel.Proofs.ColdGuardPagingNicPC
import Kernel.Proofs.NicAdminProbeSchedule
import Kernel.Proofs.NicExecCommandEdge
import Kernel.Proofs.RunServicePreserves

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry Kernel.Proofs.Checked.Ena
open scoped X86.Runtime.Syntax X86.Machine.Hardware Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {pc : Addr} {i : Nat} {o : StepObs}

namespace NicBar
variable {next base : Addr} {r : BitVec 5} {off : Nat} {src : Source}

def CommandBar (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k x y obs => PC.protect (Checked w e sig) k x y obs ∧ NicExec.CommandEdge e sig k x y obs

theorem commandQuietEdge (q : NicExec.Quiet w e sig i b c o) : NicExec.CommandEdge e sig i b c o := by
  obtain ⟨m,ret,fr⟩ := q.retired
  exact .quiet q.tracked.quiet.2.2 ⟨m,ret,fr.mono fun _ hp => .inr hp⟩

theorem commandStoreEdge (done : Retirement w e sig next off src i b c o)
    (loc : off = Reg.aqDb ∨ off = Reg.aenqHead) : NicExec.CommandEdge e sig i b c o := by
  refine .store loc ?_ done.ram
  rw [done.trigger (by rcases loc with rfl | rfl <;> decide)]
  split
  · exact .quiet rfl
  · intro u hit
    obtain rfl := List.mem_singleton.mp hit
    exact loc

theorem At.commandCost (site : At pc next r base off src) (he : EnvValid c6iMetalLayout e)
    (loc : off = Reg.aqDb ∨ off = Reg.aenqHead)
    (h : Ready w e b) (ip : b.cpu.RIP = pc) (reg : (view b).reg r = base) :
    Resume.PlanCost e sig (CommandBar w e sig) 1 i b (Result w e sig next off src i b) := by
  refine Live.single (G := Resume.Eligible sig)
    (I := fun k a => Ready w e a ∧ Span e sig (Interruption w e sig) i b k a ∧
      Matches (view b) (view a) ∧ Frame (Resume.StableByte w) b.cpu.external a.cpu.external)
    ⟨h,.zero _ _,.refl _,.refl _⟩ ?_ ?_
  · rintro k a _ _ ⟨ha,path,mt,stable⟩ blocked
    let x := raiseSignal (sig k) a
    have hx := ha.raise (sig k)
    have clear : ¬ Resume.Pending x := fun p => blocked ⟨p,hx.cpu.free,hx.cpu.run.movss⟩
    have atPc : x.cpu.RIP = pc := (congrArg View.pc (view_raise (sig k) a)).trans (mt.pc.trans ip)
    have atReg : (view x).reg r = base := by
      rw [view_raise,View.reg,mt.regs]
      exact reg
    obtain ⟨t,issue⟩ := site.issue hx.toReady clear hx.root hx.boot hx.slots hx.backed atPc atReg
    have edge : Edge e sig k a (complete e x t).1 (complete e x t).2 := issue.step.retire
    have done : Retirement w e sig next off src k a (complete e x t).1 (complete e x t).2 :=
      ⟨ha,clear,⟨pc,r,base,site,mt.pc.trans ip,by rw [View.reg,mt.regs]; exact reg⟩,t,issue,rfl,rfl⟩
    have same : Matches (view b) (view x) := by rw [view_raise]; exact mt
    have ev : (complete e x t).1.cpu.Current_Event = x.cpu.Current_Event :=
      congrArg (·.Current_Event) issue.fixed
    refine ⟨_,_,edge,⟨⟨.inr ⟨next,off,src,done⟩,
      fun eq => site.notExec ((mt.pc.trans ip).symm.trans eq)⟩,commandStoreEdge done loc⟩,
      ⟨issue.ready hx,issue.raw.pc,?_,?_,k,a,_,rfl,path,mt,stable,edge,done⟩,
      fun pending => ev.symm.trans pending⟩
    · exact issue.raw.regs.trans same.regs
    · exact issue.raw.flags.trans same.flags
  · rintro k a _ _ ⟨ha,path,mt,stable⟩ go
    have atPc : a.cpu.RIP = pc := mt.pc.trans ip
    obtain ⟨d,c,o,u,trip⟩ := Nmi.liveRoundTripWitness ha.cpu.world he ha.cpu ha.context
      (atPc.symm ▸ site.text) ha.precise ha.dma ha.bar go
    have det : Resume.Detour e sig (Interruption w e sig) k a (k+2) c :=
      trip.trip.detour (.enter ha.toReady trip) (.leave trip)
    have checked := PC.detour (P := Interruption w e sig) trip.trip
      (fun eq => site.notExec (atPc.symm.trans eq))
      (.enter ha.toReady trip) (.leave trip)
    have detour := checked.map (Q := CommandBar w e sig) (fun _ _ _ _ _ q =>
      ⟨⟨.inl q.1,q.2⟩,commandQuietEdge q.1.quiet⟩)
    exact ⟨_,c,detour,⟨ha.resume trip,path.trans det.span,
      mt.trans (Live.resumeMatches trip),stable.trans trip.trip.restore.frame⟩,trip.consumes⟩

end NicBar

namespace NicExec.Admin
def CommandStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k x y obs =>
    PC.protect (NicAdmin.ReadCheck w e sig) k x y obs ∧ NicExec.CommandEdge e sig k x y obs

theorem CommandStep.guarded (q : PC.protect (Guarded w e sig) i b c o) :
    CommandStep w e sig i b c o :=
  ⟨⟨.inl q.1,q.2⟩,NicBar.commandQuietEdge q.1.1⟩

theorem CommandStep.bar (q : NicBar.CommandBar w e sig i b c o) :
    CommandStep w e sig i b c o :=
  ⟨⟨.inr (.inr (.inr q.1.1)),q.1.2⟩,q.2⟩

end NicExec.Admin
end Kernel.Proofs.Direct
