import Kernel.Proofs.NicBarHeaderPhase
import Kernel.Proofs.NicBarGroupInspect

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar.Header
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Proofs.Registry
open EntryRestore.Nic.Link (Output)
open EntryRestore.Handoff (StringStep quietES)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure BranchSpan (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (dest : Addr) (i : Nat) (x : PlatformState) (j : Nat) (y : PlatformState)
    : Prop extends GroupSpan w e sig i x j y where
  next : y.cpu.RIP = dest
  regs : y.cpu.GPR = x.cpu.GPR
  last : ∃ k a o, i ≤ k ∧ j = k+1 ∧ Span e sig (NicExec.Quiet w e sig) i x k a ∧
    Matches (view x) (view a) ∧ a.cpu.CPL = 0 ∧ Edge e sig k a y o

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {dest p : Addr} {op : UInt8} {i : Nat} {x : PlatformState} {v : View}

private theorem branchSingle (he : EnvValid c6iMetalLayout e) (ready : Ready w e x)
    (cert : PC.Guard 1 (view x) (LoaderBoundary.KeepsDirection (view x)
      (Output dest x.cpu.GPR x.cpu.external))) :
    Resume.PlanCost e sig (PC.protect (NicExec.Guarded w e sig)) 1 i x
      (BranchSpan w e sig dest i x) := by
  cases cert with
  | @issue _ _ _ pc f site ip guard safe cont =>
    refine Live.single (G := Resume.Eligible sig)
      (I := fun _ a => Live.Ready w e a ∧ Matches (view x) (view a) ∧
        Frame (Resume.StableByte w) x.cpu.external a.cpu.external)
      ⟨ready.toReady,.refl _,.refl _⟩ ?_ ?_
    · rintro t a le path ⟨ha,ma,stable⟩ blocked
      have raised := ha.raise (sig t)
      have clear : ¬ Resume.Pending (raiseSignal (sig t) a) :=
        fun pending => blocked ⟨pending,raised.cpu.free,raised.cpu.run.movss⟩
      obtain ⟨c,o,step,post,carry⟩ :=
        Live.measure ha site.original (ma.pc.trans ip) (site.original.stable ma guard).1 clear
      have next := step.resultFrom site.original ma guard
      have frame := NicExec.stableResult site.original step ma guard stable
      cases cont (reading e sig f t a) with
      | done result =>
        obtain ⟨⟨rip,regs,ram⟩,last⟩ := result
        have early := path.map (Q := NicExec.Quiet w e sig) (fun _ _ _ _ _ s => s.1.1)
        have history := early.snoc step.edge (.issue site.original step)
        have es := history.fold (fun _ b => b.cpu.ES = x.cpu.ES) rfl
          (fun _ _ _ _ prev _ hit => (quietES hit).trans prev)
        rw [ram] at frame
        have tables := frame.mono (Q := BootPT.area) fun _ hp =>
          Inputs.stable ready.cpu.world (Direct.Inputs.tables hp)
        exact ⟨c,o,step.edge,⟨NicExec.guardedIssue site.original step ma guard safe,
          fun eq => site.skip ((ma.pc.trans ip).symm.trans eq)⟩,
          ⟨⟨NicAdmin.ready_quiet ready post history tables,frame,
            ⟨es,(congrArg dfBit next.flags).trans last⟩,history⟩,next.pc.trans rip,
            next.regs.trans regs,t,a,o,le,rfl,early,ma,ha.cpu.core.priv,step.edge⟩,carry⟩
    · rintro t a _ _ ⟨ha,ma,stable⟩ go
      have atPc : a.cpu.RIP = pc := ma.pc.trans ip
      obtain ⟨r,c,o,u,trip⟩ := Nmi.liveRoundTripWitness ha.cpu.world he ha.cpu ha.context
        (atPc.symm ▸ site.original.bytes.1) ha.precise ha.dma ha.bar go
      exact ⟨_,c,PC.detour trip.trip (fun eq => site.skip (atPc.symm.trans eq))
        ⟨.enter ha trip,.enter trip.trip.delivery⟩ ⟨.leave trip,.leave trip.trip.restore⟩,
        ⟨ha.resume trip,ma.trans (Live.resumeMatches trip),stable.trans trip.trip.restore.frame⟩,
        trip.consumes⟩

theorem captureBranch (he : EnvValid c6iMetalLayout e) (ready : Ready w e x)
    (cert : PC.Guard 1 (view x) (LoaderBoundary.KeepsDirection (view x)
      (Output dest x.cpu.GPR x.cpu.external))) :
    Resume.PlanCost e sig (PC.protect (NicAdmin.ReadCheck w e sig)) 1 i x
      (BranchSpan w e sig dest i x) :=
  (branchSingle (i := i) (sig := sig) he ready cert).map fun _ _ _ _ _ h => ⟨.inl h.1,h.2⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Sites.branchGuard (code : Sites p op) (ip : v.pc = jumpPc p) :
    PC.Guard 1 v (LoaderBoundary.KeepsDirection v
      (Output (if condHolds 5 (StatusFlags.ofRFLAGS v.flags) then busyPc p else markPc p)
        v.regs v.ram)) := by
  apply payloadAt ip
  exact .issue (payloadSite code.branch (by decide) (by decide)) rfl
    (fun _ => code.low) (fun _ => .nil) fun _ => .done ⟨⟨rfl,rfl,rfl⟩,rfl⟩

end Kernel.Proofs.Direct.NicBar.Header
