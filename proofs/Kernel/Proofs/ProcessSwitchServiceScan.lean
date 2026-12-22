import Kernel.Proofs.ProcessSwitchServiceLanding
import Kernel.Proofs.ProcessSwitchServiceAdvance
import Kernel.Proofs.PipeRetrySuspendMapped

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.PageTable
open RunGuardCold
open SlotModel.Schedule (roundSlot stateWord)
open SlotModel.SysTransition (RetryWords procWord)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 660000
set_option pp.structureInstances false

structure ServiceChange (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (i j : Nat) (p : Addr) : Prop where
  cov : CoveredPrefix e sig b (j+1)
  region : (c6iMetalLayout.slotRange 0).contains p
  excluded : ¬ ProcessView.output (traceWith e sig b i) 0 p
  diff : peek (traceWith e sig b (j+1)).cpu.external p ≠ peek (traceWith e sig b j).cpu.external p
  mapped : ProcessView.nr (traceWith e sig b) i = 0 →
    ∀ d < min (regRdx (traceWith e sig b i).cpu).toNat 4096, ∃ q,
      userByteAddress (traceWith e sig b i).cpu.external 0
        ((regRsi (traceWith e sig b i).cpu).toNat+d) true q
  tree : UserState.Tree (traceWith e sig b i).cpu.external 0

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a : PlatformState} {u : Option (Fin 16)} {ret p : Addr}
  {idle flag : Bool} {first n k j t i : Nat}

theorem ServiceChange.retry (d : ServiceChange e sig b i j p)
    (h : ParkHandler w e sig b u ret idle first n flag k x t a)
    (prev : ParkPrefix first n x.cpu.external)
    (s : ServicePending (traceWith e sig b i) x) (tj : t ≤ j) :
    ∃ l c, t < l ∧ l ≤ j ∧ ServicePending (traceWith e sig b i) c ∧ Approach w e sig b l c := by
  have body : ∃ cost r y, 0 < cost ∧ t+cost ≤ r ∧ r ≤ j ∧
      ParkReturn w e sig b u ret idle flag (procWord (roundSlot first n) x.cpu.external 14)
        t a cost r y := by
    by_cases zero : roundSlot first n = 0
    · rcases s with ready | ⟨_,words,num⟩
      · have blocked := h.entry.blocked
        rw [zero,ready] at blocked
        contradiction
      have saved : RetryWords (roundSlot first n) (traceWith e sig b i) x.cpu.external := by
        rw [zero]
        exact words
      obtain ⟨cost,r,y,pos,len,hi,out,_⟩ := retryServiceBodyMapped h zero saved num tj
        d.cov d.region d.excluded d.diff d.mapped d.tree
      exact ⟨cost,r,y,pos,len,hi,out⟩
    exact servicePeerBody h zero tj d.region d.diff
  obtain ⟨cost,r,y,pos,tr,rj,out⟩ := body
  obtain ⟨l,c,rl,lj,next,scan⟩ := serviceRescan h prev out s rj d.region d.diff
  exact ⟨l,c,by omega,lj,next,scan⟩

theorem ServiceChange.scan (d : ServiceChange e sig b i j p)
    (app : Approach w e sig b k x) (s : ServicePending (traceWith e sig b i) x)
    (kj : k ≤ j) (inside : ServiceInterval (traceWith e sig b) k j) : False := by
  suffices ∀ fuel : Nat, j < k + fuel → False from this (j+1) (by omega)
  intro fuel
  induction fuel generalizing k x with
  | zero => omega
  | succ fuel ih =>
    intro bound
    obtain ⟨u,ret,facts,start⟩ := app
    rcases start with ⟨cost,pos,plan⟩ | ⟨v,run,choice⟩
    · obtain ⟨t,y,kt,tj,_,_,stop,fr⟩ :=
        beforeByte plan facts.actual facts.covered kj d.diff
          fun _ step => serviceScanSlot facts.boot.1 step p d.region
      have pending : ServicePending (traceWith e sig b i) y := s.peer (ParkOutside.peer fr 0)
      rcases stop with idle | ⟨idle,first,n,flag,entry,prev⟩ | ⟨v,atPick,run,choice⟩
      · have again : Approach w e sig b t y := ⟨u,ret,
          idle.scan.parkFacts (fun v eq => (idle.sleeper (idle.active v eq)).2.2.1),
          .inl (scanIdle idle)⟩
        exact ih again pending tj (inside.tail (by omega)) (by omega)
      · obtain ⟨r,z,tr,rj,h⟩ := serviceDispatch entry tj d.region d.diff
        obtain ⟨l,c,rl,lj,next,again⟩ := d.retry h prev pending rj
        exact ih again next lj (inside.tail (by omega)) (by omega)
      exact servicePick atPick run choice tj (inside.tail (by omega)) d.region d.diff
    exact servicePick facts run choice kj inside d.region d.diff

end Kernel.Proofs.Direct.ProcessSwitch
