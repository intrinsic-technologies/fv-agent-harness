import Harness.Proofs.ProcessTransportAppHandshakeConfirm

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.PacketFilter
open ServiceElf.Ops Secure
open _root_.Harness.Proofs.Headline.Transport (Socket)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k n m l : Nat} {s u v : Slot.CPU} {ok : Bool}

theorem Completed.before (c : Completed r k l m u v ok) (mem : u.external = s.external)
    (regs : gpr u = gpr s) : Completed r k n m s v ok := by
  have sp : stackPtr u = stackPtr s := congrFun regs 4
  refine ⟨c.point,c.sp.trans sp,(Delta.same mem).join (sp ▸ c.delta),c.answer,?_,?_,
    c.connected,fun zero => c.marked (by rw [regs,zero])⟩
  · rw [c.verified,mem]
  · rw [c.started,mem]

theorem Flow.start {cfg : FilterConfig} {z : Socket} (f : Flow)
    (link : Nat → Socket → Slot.CPU → Prop)
    (forget : ∀ {j y b}, f.live j y b → link j y b)
    (init : ∀ {j b}, link j z b → CloseWait b cfg z → z.q.pending = [] → f.live j z b)
    (jump : ∀ {b i}, AppSend.Path s b i → gpr b = gpr s → s.RIP ≠ b.RIP →
      f.cut ∨ ∃ j, n < j ∧ link j z b)
    (p : Setup.State s 0x1568) (pending : z.q.pending = [])
    (result : gpr s 0 = 0xffffffff ∨
      (gpr s 0 = 0 ∧ CloseWait s cfg z ∧ memLoad s.external Global.state 32 = 2)) :
    f.cut ∨ ∃ m y v ok, n < m ∧ link m y v ∧ Completed r k n m s v ok ∧
      (ok = true → f.seen n m [.handshake,.verify,.peer,.negotiated]) ∧
      ((gpr s 0 = 0xffffffff ∧ ok = false ∧ y = z ∧ v.external = s.external) ∨
       (gpr s 0 = 0 ∧ f.live m y v ∧ (ok = true → f.ready y v))) := by
  obtain ⟨b,path,regs⟩ := connectTest p
  have moves : s.RIP ≠ b.RIP := by
    rw [p.rip,path.ip]
    split <;> decide
  rcases jump path regs moves with cut | ⟨l,lt,atB⟩
  · exact .inl cut
  rcases result with no | ⟨yes,wait,_⟩
  · have flag : (dword s 0 == 0) = false := by rw [dword,no]; rfl
    rw [flag] at path
    have q : Setup.State b 0x1604 := p.same (asCpu path) regs
    have exitNow : Completed r k n l s b false :=
      ⟨q.toPoint,congrFun regs 4,.same path.mem,q.bx,by rw [path.mem]; rfl,
        by rw [path.mem],fun bad => by contradiction,fun bad => by rw [no] at bad; contradiction⟩
    exact .inr ⟨l,z,b,false,lt,atB,exitNow,fun bad => by contradiction,
      .inl ⟨no,rfl,rfl,path.mem⟩⟩
  have flag : (dword s 0 == 0) = true := by rw [dword,yes]; rfl
  rw [flag] at path
  have q : Setup.State b 0x1570 := p.same (asCpu path) regs
  have live := init atB (wait.same path.mem) pending
  rcases Flow.finish (r := r) (k := k) live (f.fresh pending) q with
    cut | ⟨m,y,v,ok,le,endAt,out,record,can⟩
  · exact .inl cut
  exact .inr ⟨m,y,v,ok,Nat.lt_of_lt_of_le lt le,forget endAt,out.before path.mem regs,
    fun good => f.append (Nat.le_of_lt lt) le (f.empty (Nat.le_of_lt lt)) (record good),.inr ⟨yes,endAt,can⟩⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppHandshake
