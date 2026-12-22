import Harness.Proofs.ProcessTlsEntrySpCall
import Harness.Proofs.ServiceSecureRoots
import Harness.Proofs.ProcessTransportAppEntryStack
import Harness.Proofs.ProcessAppSendPath

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry.Config
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {s u v : Slot.CPU} {i j : Nat}

inductive LocalPath : Slot.CPU → Slot.CPU → Prop
  | nil (s : Slot.CPU) : LocalPath s s
  | read {s u : Slot.CPU} : AppSend.Unchanged s u → u.RIP.toNat < 0x100004c6e → LocalPath s u
  | versions {s u : Slot.CPU} : ServiceStep s u → ProtectedWrite s u →
      s.RIP = pcAt 0x1475 → u.RIP = pcAt 0x147c → LocalPath s u
  | join {s u v : Slot.CPU} : LocalPath s u → LocalPath u v → LocalPath s v

structure Segment (s u : Slot.CPU) : Prop where
  trace : LocalPath s u
  walk : AppSend.CleanWalk s u
  saved : Setup.Saved s u
  same : SameTransport s u

theorem Segment.refl (s : Slot.CPU) : Segment s s :=
  ⟨.nil _,.nil _,.same rfl rfl,unchanged rfl⟩

theorem Segment.read (p : AppSend.Path s u i) (sp : stackPtr u = stackPtr s)
    (low : (pcAt i).toNat < 0x100004c6e := by decide) : Segment s u :=
  ⟨.read p.unchanged (by rw [p.ip]; exact low),p.clean,.same p.mem sp,unchanged p.mem⟩

theorem Segment.join (a : Segment s u) (b : Segment u v) : Segment s v :=
  ⟨a.trace.join b.trace,a.walk.join b.walk,a.saved.join b.saved,a.same.trans b.same⟩

theorem path (p : AppSend.Path s u i) : Http.Cpu.Path s u i :=
  ⟨p.toAt,AppSend.forget p.walk,p.mem⟩

def direct : SetupOp → Bool
  | .arena | .crypto | .defaults | .r1 | .r4 | .auth | .chain | .rng
  | .protocols | .setup | .hostname | .bio => true
  | _ => false

structure Rules where
  visit : Nat → Slot.CPU → Prop
  halt : Prop
  history : Nat → Nat → List SetupOp → Prop
  prior : Nat → List SetupOp → Prop
  advance : ∀ {n m ops tail}, history n m ops → prior n (ops ++ tail) → prior m tail
  beforeStart : ∀ {n l m}, n ≤ l → l ≤ m → history l m Setup.localOrder →
    history n m Setup.localOrder
  append : ∀ {n l m ops more}, n ≤ l → l ≤ m → history n l ops → history l m more →
    history n m (ops ++ more)
  walk : ∀ {n a b}, visit n a → Segment a b →
    halt ∨ ∃ m, n ≤ m ∧ visit m b ∧ history n m []
  invoke : ∀ {n a b i j} (op : SetupOp), visit n a → Setup.State a i →
    Pushed a b op.fn.pc (pcAt j) → ServiceStep a b → op.input b →
    direct op = true → i < 0x1519 → 0x13d4 ≤ j → j ≤ 0x1519 → TlsEntrySp.Direct i j →
    prior n [op] →
    halt ∨ ∃ m u, n ≤ m ∧ visit m u ∧ Setup.State u j ∧ Kept a u ∧
      Setup.Saved a u ∧ SameTransport a u ∧ (op.success u → history n m [op])
  init : ∀ {n a}, visit n a → Setup.State a 0x13d4 →
    halt ∨ ∃ m u, n ≤ m ∧ visit m u ∧ Setup.State u 0x13f8 ∧ Setup.Saved a u ∧
      SameTransport a u ∧ history n m [.stream,.config,.roots]

def ReadyFor (r : Rules) (n : Nat) (ops : List SetupOp) : Prop :=
  ∀ front back : List SetupOp, ops = front ++ back → r.prior n front

def Run (r : Rules) (s : Slot.CPU) (j : Nat) (ops : List SetupOp)
    (extra : Slot.CPU → Prop := fun _ => True) : Prop :=
  ∀ ⦃n⦄, r.visit n s → ReadyFor r n ops → r.halt ∨ ∃ m u, n ≤ m ∧ r.visit m u ∧ Setup.Saved s u ∧
    SameTransport s u ∧ (Setup.State u 0x1604 ∨ (Setup.State u j ∧ r.history n m ops ∧ extra u))

variable {r : Rules} {ops more : List SetupOp} {extra next : Slot.CPU → Prop}

theorem Run.bind (first : Run r s i ops extra)
    (thenRun : ∀ u, Setup.State u i → extra u → Run r u j more next) :
    Run r s j (ops ++ more) next := by
  intro n link ready
  have left : ReadyFor r n ops := by
    intro front back eq
    apply ready front (back ++ more)
    rw [eq,List.append_assoc]
  rcases first link left with done | ⟨l,a,lo,mid,da,ma,out⟩
  · exact .inl done
  rcases out with fail | ⟨p,h,x⟩
  · exact .inr ⟨l,a,lo,mid,da,ma,.inl fail⟩
  have right : ReadyFor r l more := by
    intro front back eq
    apply r.advance (tail := front) h
    apply ready (ops ++ front) back
    rw [eq,List.append_assoc]
  rcases thenRun a p x mid right with done | ⟨m,b,hi,last,db,mb,out⟩
  · exact .inl done
  refine .inr ⟨m,b,Nat.le_trans lo hi,last,da.join db,ma.trans mb,?_⟩
  rcases out with fail | ⟨q,g,y⟩
  · exact .inl fail
  exact .inr ⟨q,r.append lo hi h g,y⟩

theorem Run.prepend (tail : Run r u j ops extra) (pre : Segment s u) : Run r s j ops extra := by
  intro n link ready
  rcases r.walk link pre with done | ⟨l,lo,mid,head⟩
  · exact .inl done
  have later : ReadyFor r l ops :=
    fun front back eq => r.advance (tail := front) head (ready front back eq)
  rcases tail mid later with done | ⟨m,b,hi,last,d,same,out⟩
  · exact .inl done
  refine .inr ⟨m,b,Nat.le_trans lo hi,last,pre.saved.join d,pre.same.trans same,?_⟩
  rcases out with fail | ⟨q,h,y⟩
  · exact .inl fail
  exact .inr ⟨q,r.append lo hi head h,y⟩

theorem runInitializers (r : Rules) (p : Setup.State s 0x13d4) :
    Run r s 0x13f8 [.stream,.config,.roots] := by
  intro n link _
  rcases r.init link p with done | ⟨m,u,le,last,q,d,same,h⟩
  · exact .inl done
  exact .inr ⟨m,u,le,last,d,same,.inr ⟨q,h,trivial⟩⟩

theorem invoke {k : Nat} (op : SetupOp) (p : Setup.State s i)
    (call : Pushed s u op.fn.pc (pcAt j)) (step : ServiceStep s u)
    (args : StartAccess u → Binary.Change s u (stackPtr u).toNat ((stackPtr u).toNat+8) →
      globalEnd ≤ (stackPtr u).toNat → op.input u)
    (allowed : direct op = true) (source : i < 0x1519)
    (lo : 0x13d4 ≤ j) (hi : j ≤ 0x1519) (site : TlsEntrySp.Direct i j)
    (test : ∀ a, Setup.State a j → Kept s a →
      ∃ b, Segment a b ∧ (Setup.State b 0x1604 ∨ (Setup.State b k ∧ op.success a ∧ extra b))) :
    Run r s k [op] extra := by
  obtain ⟨entry,delta,_,_⟩ := p.toPoint.push call
  have bytes := Binary.store call.mem (Nat.le_trans p.bank.room.low MemoryLayout.limit_le)
  rw [← call.sp] at bytes
  have input := args (p.access.next delta.start) bytes entry.top
  intro n link ready
  rcases r.invoke op link p call step input allowed source lo hi site (ready [op] [] rfl) with done |
    ⟨l,a,le,mid,pa,kept,da,ma,h⟩
  · exact .inl done
  obtain ⟨b,tail,out⟩ := test a pa kept
  rcases r.walk mid tail with done | ⟨m,later,last,walked⟩
  · exact .inl done
  refine .inr ⟨m,b,Nat.le_trans le later,last,da.join tail.saved,ma.trans tail.same,?_⟩
  rcases out with fail | ⟨q,ok,x⟩
  · exact .inl fail
  exact .inr ⟨q,r.append le later (h ok) walked,x⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppEntry.Config
