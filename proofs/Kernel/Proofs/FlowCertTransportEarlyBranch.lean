import Kernel.Proofs.FlowCertTransportEarlyDrainCount

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open Kernel.Proofs.Checked.Ena NicBar
open EntryRestore.Nic.Link (Output)
open NicBar.Header
open EntryRestore.Handoff (quietES)
open EntryRestore.Nic.Link (counter)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a b₀ : PlatformState} {i j k l t u h n : Nat}

theorem issueKept {pc : Addr} {f : Form} {o : StepObs} {v : View}
    (site : Site Direct.Site pc f) (step : Live.Witness w e sig pc f i x y o)
    (mt : Matches v (view x)) (guard : f.guard v)
    (safe : ∀ sample, Journal (f.eval v sample).write.journal) :
    Kept (NicExec.Guarded w e sig) i x y o := by
  refine ⟨⟨NicExec.guardedIssue site.original step mt guard (fun s => (safe s).1),
    fun eq => site.skip (step.ip.symm.trans eq)⟩,fun eq => site.rx (step.ip.symm.trans eq),?_⟩
  intro p hp
  have inp := BudgetBytes.input hp
  have res := step.resultFrom site.original mt guard
  exact (res.mem p inp).trans ((SlotModel.SysTransition.journalFrame v.ram
    (safe (reading e sig f i x)).2 p hp).trans (mt.mem p inp).symm)

omit [Kernel.Proofs.NetworkConfig] in
theorem loadOutside {pc : Addr} {f : Form} (site : NicAdmin.LoadSite pc f)
    (no : pc ≠ KernelLinkMap.pinned.execCloexecPc) (len : 0 < f.bytes.length)
    (first : f.bytes[0]? ≠ some 0x55) : OutsideEntry pc := by
  refine ⟨no,?_⟩
  rintro rfl
  have byte := congrArg (fun bs : List UInt8 => bs[0]?) site.bytes.2.2
  rw [List.getElem?_map,List.getElem?_eq_getElem (by simpa using len :
    0 < (List.range f.bytes.length).length),List.getElem_range,Option.map_some] at byte
  exact first (byte.symm.trans (by decide +kernel))

variable {dest : Addr}

theorem branchSingleKept (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e x)
    (cert : Guard 1 (view x) (LoaderBoundary.KeepsDirection (view x)
      (Output dest x.cpu.GPR x.cpu.external))) :
    Resume.PlanCost e sig (Kept (NicExec.Guarded w e sig)) 1 i x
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
        have early := path.map (Q := NicExec.Quiet w e sig) (fun _ _ _ _ _ s => s.logged.1.1)
        have history := early.snoc step.edge (.issue site.original step)
        have es := history.fold (fun _ b => b.cpu.ES = x.cpu.ES) rfl
          (fun _ _ _ _ prev _ hit => (quietES hit).trans prev)
        rw [ram] at frame
        have tables := frame.mono (Q := BootPT.area) fun _ hp =>
          Inputs.stable ready.cpu.world (Direct.Inputs.tables hp)
        exact ⟨c,o,step.edge,issueKept site step ma guard safe,
          ⟨⟨NicAdmin.ready_quiet ready post history tables,frame,
            ⟨es,(congrArg dfBit next.flags).trans last⟩,history⟩,next.pc.trans rip,
            next.regs.trans regs,t,a,o,le,rfl,early,ma,ha.cpu.core.priv,step.edge⟩,carry⟩
    · rintro t a _ _ ⟨ha,ma,stable⟩ go
      have atPc : a.cpu.RIP = pc := ma.pc.trans ip
      obtain ⟨r,c,o,u,trip⟩ := Nmi.liveRoundTripWitness ha.cpu.world he ha.cpu ha.context
        (atPc.symm ▸ site.original.bytes.1) ha.precise ha.dma ha.bar go
      exact ⟨_,c,Kept.detour ha trip
        ⟨fun eq => site.skip (atPc.symm.trans eq), fun eq => site.rx (atPc.symm.trans eq)⟩
        ⟨.enter ha trip,.enter trip.trip.delivery⟩ ⟨.leave trip,.leave trip.trip.restore⟩,
        ⟨ha.resume trip,ma.trans (Live.resumeMatches trip),stable.trans trip.trip.restore.frame⟩,
        trip.consumes⟩

theorem captureBranchKept (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e x)
    (cert : Guard 1 (view x) (LoaderBoundary.KeepsDirection (view x)
      (Output dest x.cpu.GPR x.cpu.external))) :
    Resume.PlanCost e sig (Kept (NicAdmin.ReadCheck w e sig)) 1 i x
      (BranchSpan w e sig dest i x) :=
  (branchSingleKept (i := i) (sig := sig) he ready cert).map fun _ _ _ _ _ h => h.relabel (.inl h.logged.1)

end Kernel.Proofs.Direct.NetRun.Early
