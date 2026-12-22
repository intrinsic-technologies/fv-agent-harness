import Harness.Proofs.HighHttpDriver
import Harness.Proofs.HighLinesTrace

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Proofs.Headline.Transport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def ResponseTrace (A : HighLines.Journal) : Prop :=
  ∀ {n : Nat} {z : Socket} {s : Slot.CPU}, A.visit n z s → A.ready z s →
    Http.Cpu.ResponseInput s (pcAt 0x1bd6) →
    A.cut n ∨ ∃ m y u bs, n < m ∧ A.visit m y u ∧ y.prior = z.prior ∧
      A.span n m bs ∧ Result s u (Http.response bs) ∧ Http.Cpu.AllBlocksUsed bs

structure Ordinary (A : HighLines.Journal) : Prop where
  here : ∀ n, A.span n n []
  back : A.dest (pcAt 0x1bd6)
  source : ∀ {a b : Slot.CPU}, CertWalk a b → A.dest b.RIP → A.dest a.RIP
  walk : ∀ {a b : Slot.CPU} {n : Nat} {z : Socket},
    A.visit n z a → CertWalk a b → SameTransport a b → A.dest b.RIP →
    A.cut n ∨ ∃ m, n ≤ m ∧ (n = m → a = b) ∧ A.visit m z b ∧ A.span n m []

variable {A : HighLines.Journal} {n : Nat} {z : Socket} {s a b : Slot.CPU} {xs : List Bytes}

def Along (A : HighLines.Journal) (n : Nat) (z : Socket) (s a : Slot.CPU) (xs : List Bytes) : Prop :=
  A.dest a.RIP → ∃ m y, n ≤ m ∧ (n = m → s = a) ∧ A.visit m y a ∧
    y.prior = z.prior ∧ A.span n m xs.reverse ∧ ([] ∉ xs → A.ready y a)

theorem Along.walk (r : Ordinary A) (live : ¬ A.cut n) (path : CertWalk a b)
    (same : SameTransport a b) (h : Along A n z s a xs) : Along A n z s b xs := by
  intro dest
  obtain ⟨m,y,le,eq,visit,prior,span,ready⟩ := h (r.source path dest)
  rcases r.walk visit path same dest with done | ⟨l,hi,id,last,quiet⟩
  · exact False.elim (live (A.extend span done))
  have joined := A.join span quiet (.inr rfl)
  rw [List.append_nil] at joined
  exact ⟨l,y,Nat.le_trans le hi,fun e => (eq (by omega)).trans (id (by omega)),last,prior,joined,
    fun clean => A.keep (ready clean) same⟩

theorem journalDriver (r : Ordinary A) (live : ¬ A.cut n)
    (line : HighLines.GetLineTrace A) (byte : HighLines.TakeTrace A) (z : Socket) (s : Slot.CPU) :
    ∃ d : Driver, ∀ a before, d.visit a before ↔ Along A n z s a before := by
  refine ⟨⟨Along A n z s,fun path same h => Along.walk r live path same h,?_,?_⟩,
    fun _ _ => Iff.rfl⟩
  · intro a ra xs i before h clean point bound safe range space ahead count small
    obtain ⟨m,y,le,_,visit,prior,span,ready⟩ := h (by rw [point.rip]; exact A.localPC _ (by decide) (by decide))
    obtain ⟨j,rfl,lo,hi⟩ := range
    rcases line visit (ready clean) point bound safe (A.localPC j lo hi) space ahead count small with
      cut | ⟨l,w,u,ans,rest,num,bs,lt,last,resume,id,ret,step,ok,model⟩
    · exact False.elim (live (A.extend span cut))
    refine ⟨u,ans,rest,num,bs,ret,model,ok,fun _ => ⟨l,w,by omega,
      fun bad => False.elim (by omega),last,id.trans prior,?_,
      fun good => resume (fun hit => good (List.mem_append_left _ (List.mem_reverse.mpr hit)))⟩⟩
    rw [List.reverse_append,List.reverse_reverse]
    exact A.join span step (.inl (by simpa only [List.mem_reverse] using clean))
  · intro a ra xs before h clean point bound safe range space ahead
    obtain ⟨m,y,le,_,visit,prior,span,ready⟩ := h (by rw [point.rip]; exact A.localPC _ (by decide) (by decide))
    obtain ⟨j,rfl,lo,hi⟩ := range
    rcases byte visit (ready clean) point bound safe (A.localPC j lo hi) space ahead with
      cut | ⟨l,w,u,c,rest,bs,lt,last,resume,id,ret,step,ok,model⟩
    · exact False.elim (live (A.extend span cut))
    refine ⟨u,c,rest,bs,ret,model,ok,fun _ => ⟨l,w,by omega,
      fun bad => False.elim (by omega),last,id.trans prior,?_,
      fun good => resume (fun hit => good (List.mem_append_left _ (List.mem_reverse.mpr hit)))⟩⟩
    rw [List.reverse_append,List.reverse_reverse]
    exact A.join span step (.inl (by simpa only [List.mem_reverse] using clean))

theorem responseTrace (parse : Parser) (r : Ordinary A)
    (line : HighLines.GetLineTrace A) (byte : HighLines.TakeTrace A) : ResponseTrace A := by
  intro n z s first ready input
  by_cases cut : A.cut n
  · exact .inl cut
  obtain ⟨d,visit⟩ := journalDriver r cut line byte z s
  have start : Along A n z s s [] := fun _ => ⟨n,z,Nat.le_refl _,fun _ => rfl,first,rfl,r.here n,fun _ => ready⟩
  obtain ⟨u,bs,last,res,used⟩ := parse d ((visit _ _).mpr start) input
  obtain ⟨m,y,le,same,fin,prior,span,_⟩ := (visit _ _).mp last (by rw [res.rip]; exact r.back)
  have later : n < m := by
    refine Nat.lt_of_le_of_ne le fun eq => ?_
    have impossible := input.point.rip.symm.trans ((congrArg (·.RIP) (same eq)).trans res.rip)
    exact (by decide : pcAt 0x1bda ≠ pcAt 0x1bd6) impossible
  rw [List.reverse_reverse] at span
  exact .inr ⟨m,y,u,bs,later,fin,prior,span,res,used⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
