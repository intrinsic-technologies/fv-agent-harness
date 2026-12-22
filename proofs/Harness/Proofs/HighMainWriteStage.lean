import Harness.Proofs.HighMainWrite
import Harness.Proofs.HighMainWriteTraceSpec
import Harness.Proofs.HighMainProtectedSpec
import Harness.Proofs.ProcessServiceCallsLive
import Harness.Proofs.ProcessTlsEntrySpEdges
import Harness.Proofs.ProcessTransportHighSysProtectedSpec
import Harness.Proofs.ProcessTransportHighSysStageSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain.WriteTrace

open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open _root_.Harness.Spec.Headline
open _root_.Harness.Proofs.ProcessScrub (Wiping Regular ProtectedThrough)
open ServiceTrace (Stage Through During Visit Live)
open Http.Cpu
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

structure Inputs : Prop where
  walk : ProtectedThrough
  move : HighSys.ProtectedMove
  request : PortRequest
  pipe : HighSys.PipeStage

structure Position (r : KernelRun) (k t i : Nat) (p : Code.Port) (s : Slot.CPU) : Prop where
  visit : Visit r k t i s
  launch : ∃ a, k ≤ a ∧ a < i ∧ serviceArrival r a ServiceSite.pageConsumed = true ∧
    (p ≠ .failure → ¬ Wiping r a i)

variable {r : KernelRun} {k t i j : Nat} {p : Code.Port} {s u : Slot.CPU}

theorem Position.ofLive (h : Live r k t i s) : Position r k t i p s := by
  obtain ⟨a,ka,ai,mark,prior⟩ := h.launch
  exact ⟨h.toVisit,a,ka,ai,mark,fun _ => prior⟩

theorem Position.live (h : Position r k t i p s) (normal : p ≠ .failure) :
    Live r k t i s := by
  obtain ⟨a,ka,ai,mark,prior⟩ := h.launch
  exact ⟨h.visit,a,ka,ai,mark,prior normal⟩

private theorem Position.after (h : Position r k t i p s) (le : i ≤ j)
    (visit : Visit r k t j u) (keep : ∀ a, ¬ Wiping r a i → ¬ Wiping r a j) :
    Position r k t j p u := by
  obtain ⟨a,ka,ai,mark,prior⟩ := h.launch
  exact ⟨visit,a,ka,Nat.lt_of_lt_of_le ai le,mark,fun ne => keep a (prior ne)⟩

private theorem Position.advance (h : Position r k t i p s) (le : i ≤ j) (hi : j ≤ t)
    (steps : During (Regular r k t) i j) (here : Boundary r j u) (stable : Stable s u) :
    Position r k t j p u := by
  have visit := h.visit.transport le hi (fun m lo lt => (steps m lo lt).1) here
    (stable.scratch h.visit.scratch)
  apply h.after le visit
  rintro a prior ⟨m,am,mj,wipe,target⟩
  rcases Nat.lt_or_ge m i with early | late
  · exact prior ⟨m,am,early,wipe,target⟩
  · exact (steps m late mj).2 wipe target

private theorem nextLow (p : Code.Port) (s : Slot.CPU) (n : Nat) :
    p.next s n < 0x4c6e := by
  unfold Code.Port.next
  split
  · cases p <;> decide
  · split <;> cases p <;> decide

private theorem issue (inputs : Inputs) (run : ServiceTrace.Run r k t)
    (h : Position r k t i p s) (wr : p.fd = 1) (here : At s p.top) (ready : p.ready s)
    (lt : p.used s < (p.limit s).toNat) (area : Slot.Area (p.base s) (p.limit s).toNat)
    (safe : p.Safe s)
    (clear : p = .failure → Resident s.external Code.access (List.replicate Code.accessSize 0)) :
    Stage r k t i fun l => ∃ u a b bs, Position r k t l p u ∧
      Code.Port.Result (physicalEnv r k t) p s a b u bs := by
  obtain ⟨a,path,args,post⟩ := inputs.move here ready lt
  have notRead : p.fd ≠ 0 := by rw [wr]; decide
  have req := inputs.request path.toAt args lt area (fun read => (notRead read).elim)
  apply ServiceTrace.regularBind (inputs.walk run.horizon run.view run.forms path.safe
    h.visit.lo h.visit.hi h.visit.here
    (fun dest => TlsEntrySp.Observation.offset dest path.ip (by cases p <;> decide)))
  intro j ij jt steps site
  have atSite := h.advance ij jt steps site (Stable.ofMem path.mem)
  apply Through.bind (inputs.pipe run atSite.visit req (req.writeDestinations wr) args safe lt
    (fun read => (notRead read).elim) (fun eq => by rw [path.mem]; exact clear eq) atSite.launch)
  rintro l jl lim _ ⟨b,bs,back,keep⟩
  obtain ⟨u,after,result⟩ := post back.trap
  have same : Stable s u := fun x _ => (result.unchanged wr).2 x
  have visit : Visit r k t l b := ⟨Nat.le_trans atSite.visit.lo jl,lim,back.here,back.history,
    (Stable.ofMem after.mem.symm).scratch (same.scratch h.visit.scratch)⟩
  have resumed := atSite.after jl visit keep
  apply ServiceTrace.regularBind (inputs.walk run.horizon run.view run.forms after.safe
    visit.lo visit.hi visit.here
    (fun dest => TlsEntrySp.Observation.offset dest after.ip (nextLow _ _ _)))
  intro m lm mt tail dst
  exact .inr ⟨m,Nat.le_refl _,mt,.empty,u,a,b,bs,
    resumed.advance lm mt tail dst (Stable.ofMem after.mem),result⟩

theorem loop (inputs : Inputs) (run : ServiceTrace.Run r k t)
    (h : Position r k t i p s) (wr : p.fd = 1) (here : At s p.top) (ready : p.ready s)
    (lt : p.used s < (p.limit s).toNat) (area : Slot.Area (p.base s) (p.limit s).toNat)
    (safe : p.Safe s)
    (clear : p = .failure → Resident s.external Code.access (List.replicate Code.accessSize 0))
    (I : Slot.CPU → Prop) (init : I s)
    (keep : ∀ {v a b u : Slot.CPU} {bs : Bytes}, I v →
      Code.Port.Result (physicalEnv r k t) p v a b u bs → I u) :
    Stage r k t i fun l => ∃ u, Position r k t l p u ∧ I u ∧ (At u p.abort ∨ At u p.done) := by
  suffices ∀ fuel : Nat, (p.limit s).toNat - p.used s ≤ fuel →
      Stage r k t i fun l => ∃ u, Position r k t l p u ∧ I u ∧ (At u p.abort ∨ At u p.done) from
    this _ (Nat.le_refl _)
  intro fuel
  induction fuel generalizing i s with
  | zero => intro bound; omega
  | succ fuel ih =>
    intro bound
    apply Through.bind (issue inputs run h wr here ready lt area safe clear)
    rintro j _ hi _ ⟨u,a,b,bs,next,res⟩
    have inv := keep init res
    by_cases empty : bs.length = 0
    · exact .inr ⟨j,Nat.le_refl _,hi,.empty,u,next,inv,.inl (res.error empty).1⟩
    by_cases more : p.used u < (p.limit u).toNat
    · have top := res.atNext
      have left := more
      rw [res.used,res.limit] at left
      rw [Code.Port.next,ite_eq_right empty,ite_eq_left left] at top
      have mapped : Slot.Area (p.base u) (p.limit u).toNat := by
        rw [res.base,res.limit]; exact area
      have fewer : (p.limit u).toNat - p.used u ≤ fuel := by
        rw [res.used,res.limit]; omega
      exact ih next top res.ready more mapped (res.safe safe)
        (fun eq m ok => ((res.unchanged wr).2 _).trans (clear eq m ok)) inv fewer
    have full : p.used u = (p.limit u).toNat := by
      have room := res.room.2
      rw [res.used,res.limit] at more ⊢
      omega
    exact .inr ⟨j,Nat.le_refl _,hi,.empty,u,next,inv,.inr (res.complete empty full)⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain.WriteTrace
