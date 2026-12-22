import Harness.Proofs.HighHttpRegularSpec
import Harness.Proofs.HighHttpField

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Proofs.Headline.Transport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def PendingVisit (A : HighLines.Journal) (n : Nat) (z : Socket) (s a : Slot.CPU)
    (xs : List Bytes) : Prop :=
  ∀ {b : Slot.CPU}, CleanProtectedWalk a b → SameTransport a b → Along A n z s b xs

variable {A : HighLines.Journal} {n m : Nat} {z y : Socket}
    {s a b : Slot.CPU} {xs : List Bytes}

theorem PendingVisit.start (r : HighLines.ProtectedOrdinary A) (live : ¬ A.cut n)
    (le : n ≤ m) (eq : n = m → s = a) (here : A.visit m y a)
    (prior : y.prior = z.prior) (span : A.span n m xs.reverse)
    (ready : [] ∉ xs → A.ready y a) :
    PendingVisit A n z s a xs := by
  intro b path same dest
  rcases r.walk here path same dest with cut | ⟨l,ml,id,last,more⟩
  · exact False.elim (live (A.extend span cut))
  have full := A.join span more (.inr rfl)
  rw [List.append_nil] at full
  exact ⟨l,y,Nat.le_trans le ml,fun e => (eq (by omega)).trans (id (by omega)),last,prior,full,
    fun clean => A.keep (ready clean) same⟩

theorem PendingVisit.step (h : PendingVisit A n z s a xs) (guard : Guard)
    (p : Passage a b) (same : SameTransport a b) : PendingVisit A n z s b xs := by
  intro u tail rest
  exact h (CleanProtectedWalk.join (p.guarded guard) tail) (same.trans rest)

theorem PendingVisit.here (h : PendingVisit A n z s a xs) : Along A n z s a xs :=
  h (CleanProtectedWalk.nil _) (fun _ _ => rfl)

theorem protectedEngine (guard : Guard) (r : HighLines.ProtectedOrdinary A)
    (live : ¬ A.cut n) (line : HighLines.ProtectedGetLineTrace A)
    (byte : HighLines.ProtectedTakeTrace A) (z : Socket) (s : Slot.CPU) :
    ∃ d : Engine, ∀ a before, d.visit a before ↔ PendingVisit A n z s a before := by
  refine ⟨⟨true,PendingVisit A n z s,fun p same h => PendingVisit.step h guard p same,?_,?_⟩,
    fun _ _ => Iff.rfl⟩
  · intro a ra xs i before h clean point room bound safe range space ahead count small
    obtain ⟨m,y,le,_,visit,prior,span,ready⟩ := PendingVisit.here h
      (by rw [point.rip]; exact A.localPC _ (by decide) (by decide))
    obtain ⟨j,rfl,lo,hi⟩ := range
    rcases line visit (ready clean) point room bound safe (A.localPC j lo hi) space ahead count small with
      cut | ⟨l,w,u,ans,rest,num,bs,lt,last,resume,id,ret,step,ok,model⟩
    · exact False.elim (live (A.extend span cut))
    refine ⟨u,ans,rest,num,bs,ret,model,ok,
      PendingVisit.start r live (by omega) (fun e => False.elim (by omega)) last (id.trans prior) ?_
        (fun good => resume (fun hit => good (List.mem_append_left _ (List.mem_reverse.mpr hit))))⟩
    rw [List.reverse_append,List.reverse_reverse]
    exact A.join span step (.inl (by simpa only [List.mem_reverse] using clean))
  · intro a ra xs before h clean point room bound safe range space ahead
    obtain ⟨m,y,le,_,visit,prior,span,ready⟩ := PendingVisit.here h
      (by rw [point.rip]; exact A.localPC _ (by decide) (by decide))
    obtain ⟨j,rfl,lo,hi⟩ := range
    rcases byte visit (ready clean) point room bound safe (A.localPC j lo hi) space ahead with
      cut | ⟨l,w,u,c,rest,bs,lt,last,resume,id,ret,step,ok,model⟩
    · exact False.elim (live (A.extend span cut))
    refine ⟨u,c,rest,bs,ret,model,ok,
      PendingVisit.start r live (by omega) (fun e => False.elim (by omega)) last (id.trans prior) ?_
        (fun good => resume (fun hit => good (List.mem_append_left _ (List.mem_reverse.mpr hit))))⟩
    rw [List.reverse_append,List.reverse_reverse]
    exact A.join span step (.inl (by simpa only [List.mem_reverse] using clean))

theorem Execution.protectedParser (run : Execution) (guard : Guard) : ProtectedParser := by
  intro A empty back ordinary line byte n z s first ready input stack
  by_cases cut : A.cut n
  · exact .inl cut
  obtain ⟨d,visit⟩ := protectedEngine guard ordinary cut line byte z s
  have start : PendingVisit A n z s s [] :=
    PendingVisit.start (xs := []) ordinary cut (Nat.le_refl _) (fun _ => rfl) first rfl (empty n) (fun _ => ready)
  obtain ⟨u,bs,last,res,used⟩ := run d ((visit _ _).mpr start) input (fun _ => stack)
  obtain ⟨m,y,le,same,fin,prior,span,_⟩ := (PendingVisit.here ((visit _ _).mp last))
    (by rw [res.rip]; exact back)
  have later : n < m := by
    refine Nat.lt_of_le_of_ne le fun eq => ?_
    have impossible := input.point.rip.symm.trans ((congrArg (·.RIP) (same eq)).trans res.rip)
    exact (by decide : pcAt 0x1bda ≠ pcAt 0x1bd6) impossible
  rw [List.reverse_reverse] at span
  exact .inr ⟨m,y,u,bs,later,fin,prior,span,res,used⟩

theorem protectedParser (eqWalk : HighLines.EqualWalk) (measure : HighLines.SizeWalk)
    (eqPrivate : HighLines.ProtectedEqual) (sizePrivate : HighLines.ProtectedSizeAbove) :
    ProtectedParser :=
  (executionOfParts statusWalk (fieldWalk eqWalk measure) countedWalk (chunkedWalk measure)).protectedParser
    ⟨eqPrivate,sizePrivate⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
