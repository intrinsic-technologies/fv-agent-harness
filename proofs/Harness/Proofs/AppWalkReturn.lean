import Harness.Proofs.AppWalkStart
import Harness.Proofs.ProcessTransportAppHandshakeRoute
import Harness.Proofs.ServiceSecurePayload

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppWalk
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer JobChannel.Network.Fixture
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n m t : Nat} {z : Socket} {root a s u : Slot.CPU}
    {ok : Bool} {first : Clock.Reading}

theorem clearedByte {x : Word} (eq : PhysicalMemory.read s.external x = some 0) :
    memLoad s.external x 8 = 0 := by
  apply memLoad_eq_of_memByte (by decide)
  intro i hi
  obtain rfl : i = 0 := by omega
  change memByte s.external (x + 0#64) = _
  rw [BitVec.add_zero,memByte,eq] <;> rfl

theorem callerAddress {high : Nat} (access : Secure.StartAccess root)
    (resident : Resident root.external Secure.accessAddr (mac (config r k).nicMac))
    (delta : Secure.StartDelta root s high) :
    Resident s.external Secure.accessAddr (mac (config r k).nicMac) := by
  obtain ⟨bs,src,len⟩ := access.mac
  exact (delta.mac ⟨fun i hi => src.read i (by rw [len]; exact hi),resident⟩ rfl).data

theorem restoreFrame
    (h : Secure.Setup.Opening (physicalEnv r k t) root a (pcAt 0x1af5) first)
    (delta : Secure.StartDelta a s ((stackPtr a).toNat + 24)) (sp : stackPtr s = stackPtr a) :
    Binary.floor ≤ (stackPtr s + 24).toNat ∧
    Upper s (stackPtr s + 24) (Secure.startBank root (pcAt 0x1af5)) := by
  have dist : (stackPtr a + 24).toNat = (stackPtr a).toNat + 24 := by
    rw [BitVec.toNat_add_of_lt (by exact h.point.fit)]; rfl
  rw [sp]
  exact ⟨h.low,h.upper.move delta.change (by omega)⟩

theorem returnedStack
    (h : Secure.Setup.Opening (physicalEnv r k t) root a (pcAt 0x1af5) first)
    (sp : stackPtr s = stackPtr a) (out : stackPtr u = stackPtr s + 80) :
    stackPtr u = stackPtr root + 8 := by
  rw [out,sp,←h.stack]
  simp only [BitVec.add_assoc] <;> rfl

theorem Connection.preserve (c : Connection r k n t z s ok) (view : ViewAt r k t)
    (le : n ≤ m) (link : Linked r k m t (config r k) z u)
    (mem : u.external = s.external) (quiet : QueueProof.Unsent r (k+n) (k+m)) :
    Connection r k m t z u ok := by
  rcases c with ⟨no,down,clean⟩ | ⟨up,on,⟨peer,session⟩,eligible,can⟩
  · exact .inl ⟨no,by rw [mem]; exact down,by rw [mem]; exact clean⟩
  have same : SameTransport s u := fun _ _ => by rw [mem]
  exact .inr ⟨by rw [mem]; exact up,by rw [mem]; exact on,
    ⟨peer,session.preserve view link same⟩,eligible.preserve le same quiet,
    fun yes => (can yes).preserve same⟩

theorem restore (leave : AppHandshake.Return) (p : Horizon r k t)
    (view : ViewAt r k t) (forms : ExecutesForms r t)
    (link : Linked r k n t (config r k) z s)
    (h : Secure.Setup.Opening (physicalEnv r k t) root a (pcAt 0x1af5) first)
    (delta : Secure.StartDelta a s ((stackPtr a).toNat+24)) (sp : stackPtr s = stackPtr a)
    (point : Secure.Point s 0x1604 8 []) (answer : gpr s 3 = if ok then 1 else 0)
    (verified : memLoad s.external Secure.verifiedAddr 8 = if ok then 1 else 0)
    (connection : Connection r k n t z s ok) :
    WireFromTls r t ∨ ∃ m u, n < m ∧ Linked r k m t (config r k) z u ∧
      Started r k m t z root u ok := by
  obtain ⟨low,upper⟩ := restoreFrame h delta sp
  rcases leave p view forms link (point.reduce (j := 0) (by decide)).toFrame low upper with
    done | ⟨m,u,lt,last,here,kept,out,mem,result,quiet⟩
  · exact .inl done
  have total := h.delta.start.join (delta.widen (by have := h.dist; omega))
  refine .inr ⟨m,u,lt,last,here,returnedStack h sp out,kept,
    total.join (Secure.Delta.same mem).start,?_,by rw [mem,verified],
    connection.preserve view (Nat.le_of_lt lt) last mem quiet⟩
  rw [result,dword,answer]
  cases ok <;> rfl

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppWalk
