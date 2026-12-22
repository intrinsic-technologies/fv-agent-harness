import Kernel.Proofs.ChildCreateParkSpec
import Kernel.Proofs.ChildCreatePreserve

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false
namespace Kernel.Proofs.Direct.ChildCreate
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open ProcessSwitch (Frames advanceReads beforeRescan retryByUser)
open SlotModel.Schedule (roundSlot Rechecked stateWord WakeOutside wake_outside)
open SlotModel.SysTransition (procWord)
open Assembly.Slice (PeerFrame)
open FsRun (TableBytes)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a y : PlatformState} {u : Option (Fin 16)} {ret : Addr}
  {k l m n first t : Nat} {idle flag : Bool}

omit [Kernel.Proofs.NetworkConfig] in
theorem parkTables {m d : Ram} (h : Frame ParkOutside m d) : Frame TableBytes m d :=
  (ParkOutside.records h).mono fun _ hp => hp.records

theorem ScanInvariant.slot (channels : ParkChannels) (old : PlatformState) (p : Fin 16) :
    ScanInvariant p (fun z => SlotFrame old z p) := by
  refine ⟨fun fr h => h.trans (SlotFrame.same (TableBytes.channels fr) p),?_⟩
  intro w e sig b u ret idle first n flag k x l entry _run held le user
  obtain ⟨j,a,m,r,y,lo,mid,hi,h,out,_⟩ := retryByUser entry le user
  have before : Frame ParkOutside x.cpu.external a.cpu.external :=
    h.outside.mono fun _ hp => ParkOutside.dispatch idle hp
  have same := (TableBytes.channels (parkTables before)).trans (channels out)
  exact ⟨j,a,m,r,y,lo,mid,hi,h,out,held.trans (SlotFrame.same same p)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Exclusive.tables {q : Fin 16} (h : Exclusive x q)
    (fr : Frame TableBytes x.cpu.external y.cpu.external) : Exclusive y q := by
  have same := TableBytes.channels fr
  obtain ⟨live,head,count⟩ := field_frame fr q
  refine ⟨live.trans h.live,head.trans h.head,count.trans h.count,?_,?_,?_⟩
  · exact (binding_iff same 1 2 q false).mpr h.reader
  · exact (binding_iff same 1 3 q true).mpr h.writer
  exact fun p fd wr cur => h.only p fd wr ((binding_iff same p fd q wr).mp cur)

theorem ScanInvariant.privatePipe (retry : RetryExclusive) (q : Fin 16) :
    ScanInvariant 1 (fun z => Exclusive z q) :=
  ⟨fun fr h => h.tables fr,retry q⟩

theorem advanceTables (h : ParkHandler w e sig b u ret idle first n flag k x t a)
    (prev : ParkPrefix first n x.cpu.external)
    (out : ParkReturn w e sig b u ret idle flag (procWord (roundSlot first n) x.cpu.external 14)
      t a m l y) :
    ParkTraceCosted (roundSlot first n) w e sig (fun r c =>
      ParkFacts w e sig b u ret false r c ∧ Rechecked idle first n ret 0x2085f0 (view c) ∧
      NoRunBefore first n c.cpu.external ∧ Frame TableBytes y.cpu.external c.cpu.external ∧
      ∀ p, p ≠ roundSlot first n → PeerFrame p y.cpu.external c.cpu.external) l y := by
  have plan := (h.restoreTrace prev out).map (Q := ParkAdvanceTick (roundSlot first n) w e sig)
    fun _ _ _ _ _ step => .inl ⟨u,step⟩
  refine parkTraceAfter plan (by split <;> decide) ?_
  rintro r d ⟨path,_,restore,facts,_,_,_⟩
  have outside : Frame ParkOutside y.cpu.external d.cpu.external :=
    restore.frame.mono fun _ hp => ParkOutside.retry idle hp
  have kept := Frames.scan h.facts.boot.1 path outside (roundSlot first n)
  refine ⟨_,(facts.checkWakeTrace restore.cursor restore.pc restore.sp).history.weaken ?_⟩
  rintro s c ⟨tail,_,after,fr,hit⟩
  have write : Frame (WakeOutside (roundSlot first n)) d.cpu.external c.cpu.external := by
    split at fr
    · exact wake_outside fr
    exact fr.mono fun _ hp => hp.1
  have moved : Frames (roundSlot first n) d c :=
    ⟨fun _ ne => (ParkWake.other write ne).held,advanceReads facts.boot.1 tail write⟩
  exact ⟨after,hit,beforeRescan h prev out (kept.trans moved),
    (parkTables outside).trans (ParkWake.tables write),
    fun p ne => (ParkOutside.peer outside p).trans (ParkWake.other write ne)⟩

end Kernel.Proofs.Direct.ChildCreate

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 640000
set_option pp.structureInstances false
namespace Kernel.Proofs.Direct.ChildCreate
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open ProcessSwitch (ScanPlan byUser retryPeerFrame scanAgain Approach)
open SlotModel.Schedule (stateWord roundSlot)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b x : PlatformState}
  {u : Option (Fin 16)} {ret : Addr} {k l : Nat} {p : Fin 16} {P : PlatformState → Prop}

theorem ScanInvariant.choose (keep : ScanInvariant p P)
    (hw : valid w) (user : (traceWith e sig b l).cpu.CPL = 3)
    (scan : ScanPlan w e sig b u ret k x)
    (actual : traceWith e sig b k = x) (cov : CoveredPrefix e sig b k)
    (run : stateWord x.cpu.external p = 1) (le : k ≤ l) (old : P x) :
    ∃ t y v, k < t ∧ t ≤ l ∧ ParkFacts w e sig b u ret false t y ∧
      stateWord y.cpu.external v = 1 ∧ ParkChoice v ret (view y) ∧
      stateWord y.cpu.external p = 1 ∧ P y := by
  suffices ∀ fuel : Nat, l < k + fuel →
      ∃ t y v, k < t ∧ t ≤ l ∧ ParkFacts w e sig b u ret false t y ∧
        stateWord y.cpu.external v = 1 ∧ ParkChoice v ret (view y) ∧
        stateWord y.cpu.external p = 1 ∧ P y from
    this (l+1) (by omega)
  intro fuel
  induction fuel generalizing k x with
  | zero => omega
  | succ fuel ih =>
    intro bound
    obtain ⟨d,a,lo,hi,_,stop,fr⟩ := scan.byUser actual cov le user
    have before : stateWord a.cpu.external p = 1 := (ParkOutside.peer fr p).state.trans run
    have prior : P a := keep.tables (parkTables fr) old
    rcases stop with idle | ⟨idle,first,n,flag,entry,prev⟩ | ⟨v,atPick,word,choice⟩
    · exact (idle.parked p before).elim
    · obtain ⟨j,c,m,r,z,dj,jr,rl,h,out,after⟩ := keep.retried entry before prior hi user
      obtain ⟨cost,pos,plan⟩ := advanceTables h prev out
      obtain ⟨q,y,rq,ql,_,act,facts,hit,passed,frame,others⟩ :=
        byUser plan (fun s => (s.checks (b := b) hw).2.priv)
          out.facts.actual out.facts.covered rl user
      have ne : p ≠ roundSlot first n := fun eq => absurd
        ((show stateWord a.cpu.external (roundSlot first n) = 1 from eq ▸ before).symm.trans
          entry.blocked) (by decide)
      have atQ : stateWord y.cpu.external p = 1 :=
        (others p ne).state.trans ((retryPeerFrame h out (.inl before)).state.trans before)
      obtain ⟨t,s,v,qt,tl,pick,word,choice,runnable,last⟩ :=
        ih (scanAgain facts entry.lt passed hit) act facts.covered atQ ql
          (keep.tables frame after) (by omega)
      exact ⟨t,s,v,by omega,tl,pick,word,choice,runnable,last⟩
    exact ⟨d,a,v,lo,hi,atPick,word,choice,before,prior⟩

def RestoreKeeps (p : Fin 16) (P : PlatformState → Prop) : Prop :=
  ∀ {w e sig b u ret k x l v},
    ParkFacts w e sig b u ret false k x → stateWord x.cpu.external v = 1 →
    ParkChoice v ret (view x) → stateWord x.cpu.external p = 1 → P x →
    let s := traceWith e sig b
    k ≤ l → (s l).cpu.CPL = 3 → (∀ t, k ≤ t → t < l → (s t).cpu.CPL ≠ 3) →
    (∀ t, k ≤ t → t ≤ l → Transport.live ProcessView.link (s t) p) →
    P (s l) ∨ ∃ d y, k < d ∧ d ≤ l ∧ Approach w e sig b d y ∧
      stateWord y.cpu.external p = 1 ∧ P y

theorem ScanInvariant.through (keep : ScanInvariant p P) (restore : RestoreKeeps p P)
    (approach : Approach w e sig b k x) (run : stateWord x.cpu.external p = 1) (old : P x)
    (le : k ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3)
    (first : ∀ t, k ≤ t → t < l → (traceWith e sig b t).cpu.CPL ≠ 3)
    (live : ∀ t, k ≤ t → t ≤ l → Transport.live ProcessView.link (traceWith e sig b t) p) :
    P (traceWith e sig b l) := by
  suffices ∀ fuel : Nat, l < k + fuel → P (traceWith e sig b l) from this (l+1) (by omega)
  intro fuel
  induction fuel generalizing k x with
  | zero => omega
  | succ fuel ih =>
    intro bound
    obtain ⟨u,ret,facts,next⟩ := approach
    obtain ⟨t,y,v,kt,tl,pick,word,choice,current,h⟩ :
        ∃ t y v, k ≤ t ∧ t ≤ l ∧ ParkFacts w e sig b u ret false t y ∧
          stateWord y.cpu.external v = 1 ∧ ParkChoice v ret (view y) ∧
          stateWord y.cpu.external p = 1 ∧ P y := by
      rcases next with scan | ⟨v,word,choice⟩
      · obtain ⟨t,y,v,kt,rest⟩ :=
          keep.choose facts.boot.1 user scan facts.actual facts.covered run le old
        exact ⟨t,y,v,Nat.le_of_lt kt,rest⟩
      exact ⟨k,x,v,Nat.le_refl _,le,facts,word,choice,run,old⟩
    rcases restore pick word choice current h tl user
        (fun i lo => first i (Nat.le_trans kt lo)) (fun i lo => live i (Nat.le_trans kt lo))
        with done | ⟨d,z,td,dl,again,runnable,last⟩
    · exact done
    exact ih again runnable last dl (fun i lo => first i (by omega))
      (fun i lo => live i (by omega)) (by omega)

end Kernel.Proofs.Direct.ChildCreate
