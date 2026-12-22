import Harness.Proofs.HighMainWriteIteration

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain

open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open Http.Cpu
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

namespace Write

variable {r : KernelRun} {k n m t : Nat} {s : Slot.CPU}
  {p : Code.Port} {xs bs ys out : Bytes}

theorem appendPrefix (split : bs ++ ys = xs) (pre : out <+: ys) : bs ++ out <+: xs := by
  obtain ⟨rest,eq⟩ := pre
  exact ⟨rest,by rw [List.append_assoc,eq,split]⟩

def Finished (r : KernelRun) (k n t : Nat) (p : Code.Port)
    (xs : Bytes) (I : Slot.CPU → Prop) : Prop :=
  ∃ m u out, n < m ∧ k+m ≤ t ∧ Boundary r (k+m) u ∧ I u ∧
    Receipt r k n m out ∧ out <+: xs ∧
    (At u p.abort ∨ At u p.done ∧ out = xs) ∧
    (p = .replyHead → HeaderArrival r k n (k+m))

theorem observe (inputs : Inputs) (run : Run r k t)
    (bound : k+n ≤ t) (src : Boundary r (k+n) s)
    (wr : p.fd = 1) (here : At s p.top) (ready : p.ready s)
    (lt : p.used s < (p.limit s).toNat) (area : Slot.Area (p.base s) (p.limit s).toNat)
    (size : xs.length + p.used s = (p.limit s).toNat)
    (data : Resident s.external (bump (p.base s) (p.used s)) xs)
    (I : Slot.CPU → Prop) (init : I s)
    (keep : ∀ {v a b u : Slot.CPU} {chunk : Bytes}, I v →
      Code.Port.Result (physicalEnv r k t) p v a b u chunk → I u) :
    Partial r k n (t-k) p xs ∨ Finished r k n t p xs I := by
  suffices ∀ fuel : Nat, xs.length ≤ fuel →
      Partial r k n (t-k) p xs ∨ Finished r k n t p xs I from
    this _ (Nat.le_refl _)
  intro fuel
  induction fuel generalizing n s xs with
  | zero => intro small; omega
  | succ fuel ih =>
    intro small
    rcases iteration inputs run bound src wr here ready lt area size data with
      stop | ⟨j,u,a,b,chunk,later,hi,back,res,issued,entered⟩
    · exact .inl stop
    obtain ⟨sent,len,pending⟩ := res.write wr size data
    have split : chunk ++ xs.drop chunk.length = xs :=
      (congrArg (· ++ xs.drop chunk.length) sent).trans (List.take_append_drop _ _)
    have inv := keep init res
    by_cases empty : chunk.length = 0
    · exact .inr ⟨j,u,chunk,later,hi,back,inv,issued,⟨_,split⟩,.inl (res.error empty).1,entered⟩
    by_cases more : p.used u < (p.limit u).toNat
    · have top := res.atNext
      have left := more
      rw [res.used,res.limit] at left
      rw [Code.Port.next,ite_eq_right empty,ite_eq_left left] at top
      have mapped : Slot.Area (p.base u) (p.limit u).toNat := by
        rw [res.base,res.limit]; exact area
      have fewer : (xs.drop chunk.length).length ≤ fuel := by rw [List.length_drop]; omega
      rcases ih hi back top res.ready more mapped len pending inv fewer with
        ⟨tail,log,pre,_⟩ | ⟨l,v,tail,next,endBound,last,final,log,pre,exit,_⟩
      · exact .inl ⟨chunk ++ tail,issued.join log,appendPrefix split pre,
          fun head _ => extendArrival (entered head) (by omega)⟩
      refine .inr ⟨l,v,chunk ++ tail,Nat.lt_trans later next,endBound,last,final,
        issued.join log,appendPrefix split pre,?_,fun head => extendArrival (entered head) (by omega)⟩
      rcases exit with error | ⟨done,all⟩
      · exact .inl error
      · exact .inr ⟨done,by rw [all,split]⟩
    have full : p.used u = (p.limit u).toNat := by omega
    have noneLeft := List.length_eq_zero_iff.mp
      (show (xs.drop chunk.length).length = 0 by omega)
    rw [noneLeft,List.append_nil] at split
    exact .inr ⟨j,u,chunk,later,hi,back,inv,issued,by rw [split]; exact List.prefix_rfl,
      .inr ⟨res.complete empty full,split⟩,entered⟩

end Write

theorem failureWriteJournal (inputs : Write.Inputs) : FailureWriteJournal := by
  intro r k n t root origin o s ret run bound src send zero
  have data := send.pending.data
  rw [zero,List.drop_zero] at data
  have len : Code.Failure.bytes.length + Code.Port.failure.used s = 5 := by rw [zero]; rfl
  rcases Write.observe inputs run bound src (p := .failure) (xs := Code.Failure.bytes) rfl send.here send.ready send.lt
      (failureArea send) len (by rw [zero]; exact data) (fun u => Code.Failure.Caller root origin o u ret)
      send.toCaller (fun h result => h.next result) with
    ⟨out,log,pre,_⟩ | ⟨m,u,out,later,hi,back,caller,log,pre,stop,_⟩
  · exact .inl ⟨log.untilCut (by omega),out,log.sent,pre⟩
  exact .inr ⟨m,u,later,hi,back,caller,stop.elim id And.left,log.quiet,out,log.sent,pre⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
