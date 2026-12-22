import Harness.Proofs.ProcessTransportAppHandshakeCalls
import Harness.Proofs.ProcessTransportAppHandshakeName
import Harness.Proofs.SpecBridge.ServiceSecurity

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Secure Secure.Setup
open _root_.Harness.Proofs.Headline.Transport (Socket)
open _root_.Harness.Proofs.SpecBridge.ServiceSecurity (byteSource_iff cStringAt_iff)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

local notation "Check" => _root_.Harness.Spec.ServiceSecurity.SetupOp

inductive LocalMove (s v : Slot.CPU) : Prop
  | guard {i : Nat} (p : Setup.State s i) (low : (pcAt i).toNat < 0x100004c6e)
      (path : AppSend.Unchanged s v) (d : Saved s v)
  | connect (p : Setup.State s 0x1570) (edge : ServiceStep s v)
      (put : PutByte s v 0x1577 connectedAddr 1) (d : Continuing s v)
  | approve {a : Slot.CPU} (p : Setup.State s 0x15f4) (edge : ServiceStep s a)
      (put : PutByte s a 0x15fb verifiedAddr 1) (path : AppSend.Unchanged a v)
      (sp : stackPtr v = stackPtr s) (answer : gpr v 3 = 1)

structure Flow where
  live : Nat → Socket → Slot.CPU → Prop
  ready : Socket → Slot.CPU → Prop
  fresh : ∀ {z : Socket} {s}, z.q.pending = [] → ready z s
  keep : ∀ {z s u}, ready z s → SameTransport s u → ready z u
  cut : Prop
  seen : Nat → Nat → List Check → Prop
  empty : ∀ {n m}, n ≤ m → seen n m []
  append : ∀ {n l m ops more}, n ≤ l → l ≤ m →
    seen n l ops → seen l m more → seen n m (ops ++ more)
  move : ∀ {n z s v}, live n z s → AppSend.CleanWalk s v → AppSend.BeforeClose s.RIP →
    SameTransport s v → LocalMove s v → cut ∨ ∃ m, n ≤ m ∧ live m z v
  compare : ∀ {n z s} {bs : Bytes}, live n z s → Setup.State s 0x15e1 →
    ToolsArgs.CStringAt s (gpr s 0) bs → (gpr s 0).toNat + (bs ++ [0]).length ≤ globalEnd →
    cut ∨ ∃ m v, n ≤ m ∧ live m z v ∧ (ready z s → ready z v) ∧ Setup.State v 0x15f0 ∧ Saved s v ∧
      (dword v 0 = 0 ↔ bs = "http/1.1".toUTF8.data.toList)
  clock : ∀ {n z s}, live n z s → ready z s → Setup.State s 0x1587 →
    cut ∨ ∃ m v, n < m ∧ live m z v ∧ ready z v ∧ Setup.State v 0x158c ∧ Saved s v
  invoke : ∀ {n z s a u i j op}, live n z s → ready z s → Call s a u i j op →
    cut ∨ ∃ m y v, n < m ∧ live m y v ∧ LibraryReturn op.fn u v ∧
      (op.success v → seen n m [op]) ∧ (op.success v → ready y v)

variable {f : Flow} {n m i j l : Nat} {z y : Socket} {s a u v : Slot.CPU}
  {ops more : List Check} {op : Check} {accept : Bool}

def Stage (f : Flow) (n : Nat) (_z : Socket) (s : Slot.CPU) (j : Nat) (ops : List Check) : Prop :=
  f.cut ∨ (∃ m y v, n ≤ m ∧ f.live m y v ∧ Setup.State v 0x1604 ∧ Saved s v) ∨
    ∃ m y v, n ≤ m ∧ f.live m y v ∧ f.ready y v ∧ Setup.State v j ∧ Saved s v ∧ f.seen n m ops

theorem Stage.thenDo (first : Stage f n z s i ops)
    (next : ∀ {m y v}, f.live m y v → f.ready y v → Setup.State v i → Stage f m y v j more) :
    Stage f n z s j (ops ++ more) := by
  rcases first with cut | fail | ⟨m,y,v,le,h,ready,p,d,seen⟩
  · exact .inl cut
  · exact .inr (.inl fail)
  rcases next h ready p with cut | ⟨l,w,b,lt,g,q,e⟩ | ⟨l,w,b,lt,g,clear,q,e,last⟩
  · exact .inl cut
  · exact .inr (.inl ⟨l,w,b,Nat.le_trans le lt,g,q,d.join e⟩)
  exact .inr (.inr ⟨l,w,b,Nat.le_trans le lt,g,clear,q,d.join e,f.append le lt seen last⟩)

theorem Flow.test (h : f.live n z s) (p : Setup.State s i) (check : Test s j accept)
    (openAt : AppSend.BeforeClose (pcAt i) := by decide) (low : (pcAt i).toNat < 0x100004c6e := by decide) :
    f.cut ∨ ∃ m v, n ≤ m ∧ f.live m z v ∧
      Setup.State v (if accept then j else 0x1604) ∧ Saved s v ∧
      gpr v = gpr s ∧ v.external = s.external := by
  obtain ⟨v,path,regs⟩ := check
  have same : SameTransport s v := by intro x _; rw [path.mem]
  have saved := Saved.same path.mem (congrFun regs 4)
  rcases f.move h path.clean (by rw [p.rip]; exact openAt) same
      (.guard p low path.unchanged saved) with cut | ⟨m,le,live⟩
  · exact .inl cut
  exact .inr ⟨m,v,le,live,p.same (asCpu path) regs,saved,regs,path.mem⟩

theorem Flow.checkedCall (h : f.live n z s) (ready : f.ready z s) (call : Call s a u i j op)
    (guard : ∀ {v}, Setup.State v j → ∃ ok, Test v l ok ∧ (ok = true → op.success v))
    (openAt : AppSend.BeforeClose (pcAt j) := by decide) (low : (pcAt j).toNat < 0x100004c6e := by decide) :
    Stage f n z s l [op] := by
  rcases f.invoke h ready call with cut | ⟨m,y,v,lt,g,r,record,resume⟩
  · exact .inl cut
  obtain ⟨p,d⟩ := call.resume r
  obtain ⟨ok,test,success⟩ := guard p
  rcases Flow.test g p test openAt low with cut | ⟨k,b,le,last,q,e,_,mem⟩
  · exact .inl cut
  cases yes : ok with
  | false =>
    rw [yes] at q
    exact .inr (.inl ⟨k,y,b,Nat.le_trans (Nat.le_of_lt lt) le,last,q,d.join e⟩)
  | true =>
    rw [yes] at q
    exact .inr (.inr ⟨k,y,b,Nat.le_trans (Nat.le_of_lt lt) le,last,
      f.keep (resume (success yes)) (by intro x _; rw [mem]),q,d.join e,
      f.append (Nat.le_of_lt lt) le (record (success yes)) (f.empty le)⟩)

theorem Flow.handshake (h : f.live n z s) (ready : f.ready z s) (p : Setup.State s 0x1577) :
    Stage f n z s 0x1587 [.handshake] := by
  obtain ⟨a,u,c⟩ := handshakeCall p
  exact Flow.checkedCall h ready c (fun q => ⟨_,handshakeTest q,fun ok => eq_of_beq ok⟩)

theorem Flow.deadline (h : f.live n z s) (ready : f.ready z s) (p : Setup.State s 0x1587) :
    Stage f n z s 0x15a3 [] := by
  rcases f.clock h ready p with cut | ⟨m,v,lt,g,can,q,d⟩
  · exact .inl cut
  rcases Flow.test g q (timeTest q) with cut | ⟨k,b,le,last,state,e,_,mem⟩
  · exact .inl cut
  split at state
  · exact .inr (.inr ⟨k,z,b,Nat.le_trans (Nat.le_of_lt lt) le,last,
      f.keep can (by intro x _; rw [mem]),state,d.join e,f.empty (Nat.le_trans (Nat.le_of_lt lt) le)⟩)
  exact .inr (.inl ⟨k,z,b,Nat.le_trans (Nat.le_of_lt lt) le,last,state,d.join e⟩)

theorem Flow.verify (h : f.live n z s) (ready : f.ready z s) (p : Setup.State s 0x15a3) :
    Stage f n z s 0x15bf [.verify] := by
  rcases Flow.test h p (versionTest p) with cut | ⟨m,v,le,g,q,d,_,mem⟩
  · exact .inl cut
  split at q
  case isFalse => exact .inr (.inl ⟨m,z,v,le,g,q,d⟩)
  rename_i good
  have version : memLoad v.external versionAddr 32 = 0x304 := by rw [mem]; exact eq_of_beq good
  obtain ⟨a,u,c⟩ := verifyCall q version
  have part : Stage f m z v 0x15bf [.verify] :=
    Flow.checkedCall g (f.keep ready (by intro x _; rw [mem])) c (fun t => ⟨_,verifyTest t,fun ok => eq_of_beq ok⟩)
  rcases part with cut | ⟨k,y,b,lt,last,r,e⟩ | ⟨k,y,b,lt,last,can,r,e,obs⟩
  · exact .inl cut
  · exact .inr (.inl ⟨k,y,b,Nat.le_trans le lt,last,r,d.join e⟩)
  exact .inr (.inr ⟨k,y,b,Nat.le_trans le lt,last,can,r,d.join e,f.append le lt (f.empty le) obs⟩)

theorem Flow.peer (h : f.live n z s) (ready : f.ready z s) (p : Setup.State s 0x15bf) :
    Stage f n z s 0x15d0 [.peer] := by
  obtain ⟨a,u,c⟩ := peerCall p
  refine Flow.checkedCall h ready c ?_
  intro v q
  refine ⟨_,peerTest q,?_⟩
  intro ok
  change gpr v 0 ≠ 0
  intro zero
  rw [zero] at ok
  contradiction

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake
