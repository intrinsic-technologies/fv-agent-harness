import Kernel.Proofs.ProcessFilesWriteCountResult
import Kernel.Proofs.ProcessPipeCallPark
import Kernel.Proofs.ProcessSwitchLastRetry
import Kernel.Proofs.ProcessSwitchAll
import Harness.Proofs.FamilyChoice

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

namespace Harness.Proofs.ProcessWorkRun.Child
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.SlotModel.Schedule (roundSlot)
open Kernel.Proofs.Direct.ProcessSwitch
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {j l : Nat} {i : Fin 16} {ip : Addr}

private theorem countedPark {u : Option (Fin 16)} {ret : Addr} {idle flag : Bool}
    {first n k t : Nat} {x a : PlatformState}
    (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x t a)
    (nonzero : roundSlot first n ≠ 0)
    (nr : procWord (roundSlot first n) x.cpu.external 14 = 1)
    (before : t < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ m r y, t < r ∧ r ≤ l ∧ RunGuardCold.ParkReturn w e sig b u ret idle flag 1 t a m r y ∧
      y.cpu.GPR[0] ≠ 0xfffffffffffffff5 := by
  have st := retrySp_cases idle
  obtain ⟨ready,src⟩ := ParkHandler.writeEntry h nr
  have hw := ready.world
  obtain ⟨m,pos,plan⟩ := Files.countedTrapPlan (C := True) (sig := sig) (k := t)
    h.facts.boot.2.1 hw (fun _ => nonzero) src ready h.facts.segments (parkCode h.facts)
  have paired := PipeEffects.pairedRows b plan
    (fun hit => ⟨⟨CodeCheck.control hit.1,
      ⟨fun q v mem hp => (CodeCheck.check hit.1).1.1.1.1 q v mem (NonRow.phys hp),
        (CodeCheck.check hit.1).1.1.1.2⟩,
      (CodeCheck.check hit.1).1.1.2⟩,CodeCheck.skip hit.1⟩)
    h.facts.available hw (fun _ _ hp => PoolLog.not_dma hp) (fun _ _ hp => PoolLog.not_nic hw hp)
  obtain ⟨r,y,early,rl,history,_,⟨body,elapsed,counted,kc⟩,_⟩ :=
    byUser paired (fun hit => (CodeCheck.control hit.1.1).1.priv.1)
      h.facts.actual h.facts.covered (Nat.le_of_lt before) user
  have secure := body.map (Q := SlotModel.HighCert.TrapSecure (fun _ => False)
      (SlotModel.HighCopy.PoolLog w) w e sig) fun _ _ _ _ _ hit => (CodeCheck.control hit.1).1
  have mx := RunGuardCold.mxcsrSpan body (fun hit => (CodeCheck.check hit.1).1.1.1.2)
  obtain ⟨rd,seg,kb,d,c,backing,z,result,rel,stable⟩ := counted
  refine ⟨m,r,y,by omega,rl,?_,?_⟩
  · have out := result.raw
    have res : SlotModel.HighCert.TrapResult (fun _ => False) w e a
        (SlotModel.DwordCompare.Write.RawPost w (view a) (roundSlot first n)
          (SlotModel.Schedule.retrySp idle - 104) 0x20858a) y :=
      ⟨rd,seg,kb,d,c,backing,z,out,rel,stable⟩
    have fr := writeKeptFrame src res
    have low := writeLowFrame fr
    have boot := writeBootFrame fr
    have driver := writeDriverFrame src res
    have mem : Frame Inputs z.ram (view y).ram :=
      rel.mem.mono fun _ hp => Kernel.Proofs.Direct.HighCert.Support.inputs _ hp
    have tab : FsRun.RuntimeTables w y.cpu.external :=
      (out.tables src).1.frame (mem.mono fun _ hp => FsRun.Records.input hp)
    have ch : FsRun.SameChannels a.cpu.external y.cpu.external :=
      (out.tables src).2.trans (FsRun.TableBytes.channels
        (mem.mono fun _ hp => FsRun.Records.input (FsRun.TableBytes.records hp)))
    exact RunGuardCold.ParkReturn.ofEffects h.facts
      (history.map fun _ _ _ _ _ hit => hit.2.1) elapsed
      (writeRetryReturn st h.facts.back src res)
      (SlotModel.HighCert.TrapSecure.priorBlock secure h.facts.prior) mx
      (fun v _ => peerFrameOf low boot v) (fun v => .inl (readState low v))
      (parkEffectsOf h.facts secure kb backing low boot driver tab ch)
      (readOrigin h.facts res kc boot)
  · change (view y).regs[0] ≠ _
    rw [rel.regs]
    exact result.noRetry

private theorem afterPark (last : LastRetry w e sig b j i ip 1 l) (nonzero : i ≠ 0)
    (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l)
    (next : ProcessView.Next (Kernel.Spec.Execution.traceWith e sig b) i j l)
    (user : (traceWith e sig b l).cpu.CPL = 3) :
    (Kernel.Spec.Execution.traceWith e sig b l).cpu.GPR[0] ≠ 0xfffffffffffffff5 := by
  obtain ⟨u,ret,idle,first,n,flag,k,x,t,a,jk,kt,tl,same,saved,h,prev,success⟩ := last
  subst i
  have nr : procWord (roundSlot first n) x.cpu.external 14 = 1 := saved.words.result.read
  obtain ⟨m,r,y,tr,rl,out,code⟩ := countedPark h nonzero nr tl user
  have yes := success tr rl out
  have waiting : Waiting w e sig b j (roundSlot first n) ip 1 2 k x :=
    ⟨saved,by rw [h.entry.facts.actual]; exact Frame.refl _⟩
  rw [← nr] at out
  obtain ⟨_,_,land,_⟩ := waiting.wakeChosen h prev out yes (by omega) rl cov next
  rw [(land.registers (ProcessBoundary.replay h.facts.boot) next.order).2.1]
  exact code

theorem writeCode (boot : Booted pin w e b)
    (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l)
    (call : ProcessView.Call pin (Kernel.Spec.Execution.traceWith e sig b) i j)
    (number : (Kernel.Spec.Execution.traceWith e sig b j).cpu.GPR[0] = 1)
    (nonzero : i ≠ 0)
    (next : ProcessView.Next (Kernel.Spec.Execution.traceWith e sig b) i j l) :
    (Kernel.Spec.Execution.traceWith e sig b l).cpu.GPR[0] ≠ 0xfffffffffffffff5 := by
  have sim : Kernel.Proofs.Refinement.Match e sig b := ProcessBoundary.replay boot
  obtain ⟨entry,n,addr,issued⟩ := ProcessBoundary.issued boot (cov.mono next.order) call
  have user := next.stop.1
  rw [sim.state cov] at user
  rw [sim.state (cov.mono (Nat.le_of_lt next.order))] at number
  have nr : regRax (traceWith e sig b j).cpu = 1 := number
  obtain ⟨t,tl,_,ans⟩ := ProcessFiles.countedResult entry issued
    (by rw [nr]; rfl) next.order (.inl user)
  have code := ans.noRetry
  obtain ⟨rp,long,_⟩ := ans
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  have atC := sim.covered.mp (cov.mono tl)
  have calls := preservesIssues boot cov next
  by_cases block : (view (traceWith e sig b t)).regs[0] = kBlock
  · have ready := rp.blocked entry.here entry.src chk issued (by decide : 0 < 1) long
      (by rw [nr]; unfold Assembly.Slice.RetryNumber; decide) block
    obtain ⟨m,d,lo,ml,_,_,park,held,_⟩ :=
      byUser (blockTrace issued.start rp ready) (fun s => s.raw.kernel.priv.1) rfl atC tl user
    rw [nr] at held
    exact afterPark (held.lastRetry park (by omega) ml cov next
      (calls addr 1 2 (.inr rfl))) nonzero cov next user
  have plan := SlotModel.RandomRow.Replied.answerFramed issued.env entry.here entry.src chk
    issued rp long block
  obtain ⟨m,d,lo,ml,_,_,pick,res,_⟩ := byUser plan
    (fun s => (s.guarded entry.here.boot.1).priv) rfl atC tl user
  obtain ⟨_,land,_⟩ := (SavedIssue.pick pick).answerComplete
    (pick.ready (by decide) res) (by omega) ml cov next (calls addr _ 1 (.inl rfl))
  rw [(land.registers sim next.order).2.1]
  exact code

end Harness.Proofs.ProcessWorkRun.Child
