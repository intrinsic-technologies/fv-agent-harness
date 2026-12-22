import Kernel.Proofs.ProcessSwitchRetryReads
import Kernel.Proofs.ProcessSwitchAdvance
import Kernel.Proofs.ProcessSwitchFault

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch.SlotTable
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.Schedule (stateWord HeldBytes)
open SlotModel.ProcessRun.Orphan (frame_live)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 680000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x z : PlatformState} {u : Option (Fin 16)} {ret : Addr}
  {idle flag : Bool} {first n k l : Nat} {i : Fin 16}

abbrev Kept (i : Fin 16) (z x : PlatformState) : Prop :=
  Frame (c6iMetalLayout.slotTables i).contains z.cpu.external x.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem ofHeld {v : Fin 16} {a c : Ram} (h : Frame (HeldBytes v) a c) (s : Fin 16) :
    Frame (c6iMetalLayout.slotTables s).contains a c :=
  h.mono fun _ hp => .inl (UserState.PageReads.slot hp).1

theorem rescan (held : Kept i z x)
    (entry : ParkEntry w e sig b u ret idle first n flag k x)
    (prev : ParkPrefix first n x.cpu.external)
    (live : Transport.live ProcessRun.lm x i)
    (hi : k ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ t c, k < t ∧ t ≤ l ∧ Kept i z c ∧ ParkFacts w e sig b u ret false t c ∧
      ScanPlan w e sig b u ret t c := by
  obtain ⟨j,a,m,r,y,kj,jr,rl,h,out,_,_⟩ := retryPeerByUser entry hi user
  have alive := (frame_live (c := x) (.refl _) i).mp live
  have through : Kept i x y := ofHeld (retryPeerFrame (i := i) h out alive).held i
  obtain ⟨_,pos,plan⟩ := advancePeers h prev out
  obtain ⟨t,c,lo,tl,_,_,facts,hit,prior,fr,_⟩ := byUser plan
    (fun step => (step.checks (b := b) h.facts.boot.1).2.priv)
    out.facts.actual out.facts.covered rl user
  exact ⟨t,c,by omega,tl,Frame.trans (Frame.trans held through) (UserState.slot_frame (fr.reads i)),
    facts,scanAgain facts h.entry.lt prior hit⟩

def TableChoice (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (z : PlatformState) (k l : Nat) : Prop :=
  ∃ t y u ret v, k ≤ t ∧ t ≤ l ∧ Kept i z y ∧ ParkFacts w e sig b u ret false t y ∧
    stateWord y.cpu.external v = 1 ∧ ParkChoice v ret (view y)

theorem choose (held : Kept i z x) (app : Approach w e sig b k x)
    (hi : k ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3)
    (live : ∀ t, k ≤ t → t ≤ l → Transport.live ProcessRun.lm (traceWith e sig b t) i) :
    TableChoice w e sig b i z k l := by
  suffices ∀ fuel : Nat, l < k + fuel → TableChoice w e sig b i z k l from this (l+1) (by omega)
  intro fuel
  induction fuel generalizing k x with
  | zero => omega
  | succ fuel ih =>
    intro bound
    obtain ⟨u,ret,p,start⟩ := app
    rcases start with plan | ⟨v,run,pick⟩
    · obtain ⟨t,c,kt,tl,_,cut,fr⟩ := plan.byUser p.actual p.covered hi user
      have atCut : Kept i z c := Frame.trans held (ofHeld (ParkOutside.peer fr i).held i)
      have follow {r d} (tr : t ≤ r) (rl : r ≤ l) (pending : Kept i z d)
          (again : Approach w e sig b r d) : TableChoice w e sig b i z k l := by
        obtain ⟨s,y,u',ret',v,rs,sl,data,facts,run,pick⟩ :=
          ih pending again rl (fun q rq ql => live q (by omega) ql) (by omega)
        exact ⟨s,y,u',ret',v,by omega,sl,data,facts,run,pick⟩
      rcases cut with idle | ⟨idle,first,n,flag,entry,prev⟩ | ⟨v,facts,run,pick⟩
      · exact follow (Nat.le_refl _) tl atCut ⟨u,ret,
          idle.scan.parkFacts (fun v eq => (idle.sleeper (idle.active v eq)).2.2.1),
          .inl (scanIdle idle)⟩
      · have alive := live t (Nat.le_of_lt kt) tl
        rw [entry.facts.actual] at alive
        obtain ⟨r,d,tr,rl,next,after,scan⟩ := rescan atCut entry prev alive tl user
        exact follow (Nat.le_of_lt tr) rl next ⟨u,ret,after,.inl scan⟩
      exact ⟨t,c,u,ret,v,Nat.le_of_lt kt,tl,atCut,facts,run,pick⟩
    exact ⟨k,x,u,ret,v,Nat.le_refl _,hi,held,p,run,pick⟩

end Kernel.Proofs.Direct.ProcessSwitch.SlotTable
