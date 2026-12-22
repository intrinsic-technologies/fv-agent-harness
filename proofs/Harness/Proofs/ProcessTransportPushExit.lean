import Harness.Proofs.ProcessTransportPushEnter

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {root s t : X86.State σ} {i j n : Nat} {vs : List Word}

theorem pushTest {ok : Bool} (p : At s 0xd75)
    (value : gpr s 0 = if ok then 0 else 0xffffffff) :
    ∃ t, CertPath s t (if ok then 0xd79 else 0xdcc) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ga,ea⟩ := (CertPath.start p).plain (op := opd75 p.wide) 0xd77
    (pinnedd75 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := opd77 p.wide) 0xdcc 0xd79 8
    (pinnedd77 p.wide) pa.ip rfl rfl
  have sf : (CoreTransfer.status a).SF = (dword s 0 &&& dword s 0).msb :=
    ea.flags.2.2.2.2.1
  rw [CoreTransfer.cond,condHolds_8,sf,BitVec.and_self,dword,value] at pt
  refine ⟨t,?_,gt.trans ga⟩
  cases ok <;> exact pt

omit [DataModel σ] in
private theorem pushCode (ok : Bool) (p : At s (if ok then 0xdd1 else 0xdcc))
    (zero : gpr s 3 = 0) :
    ∃ t, CertPath s t 0xdd3 ∧ Keep s t [0,3] ∧ gpr t 0 = if ok then 0 else 0xffffffff := by
  cases ok
  · obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := opdcc p.wide) 0xdd1 3 0xffffffff
      (pinneddcc p.wide) p.ip rfl rfl
    obtain ⟨t,pt,gt⟩ := pa.edit (op := opdd1 p.wide) 0xdd3 0
      ((dword a 3).setWidth 64) (pinneddd1 p.wide) pa.ip rfl rfl
    refine ⟨t,pt,?_,by rw [gt,dword,ga]; rfl⟩
    intro j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    simp only [gt,ga,setReg,free.1,free.2,ite_false]
  · obtain ⟨t,pt,gt⟩ := (CertPath.start p).edit (op := opdd1 p.wide) 0xdd3 0
      ((dword s 3).setWidth 64) (pinneddd1 p.wide) p.ip rfl rfl
    refine ⟨t,pt,?_,by rw [gt,dword,zero]; rfl⟩
    intro j free
    have ne : j ≠ 0 := by simp at free; exact free.1
    simp only [gt,setReg,ne,ite_false]

theorem PushFrame.leave [StackModel σ] (ok : Bool)
    (q : PushFrame root s (if ok then 0xdd1 else 0xdcc) n (pcAt j :: vs))
    (limit : (pcAt j).toNat < 0x100100000) (safe : SafeReturn (pcAt j)) :
    ∃ t, Fr t j 0 vs ∧ CertWalk s t ∧ Kept root t ∧ stackPtr t = stackPtr root + 8 ∧
      (gpr t 0 = if ok then 0 else 0xffffffff) ∧ t.external = s.external := by
  obtain ⟨a,pa,ka,value⟩ := pushCode ok q.here q.zero
  have sp : stackPtr a = stackPtr s := ka 4 (by decide)
  have frame : Fr a 0xdd3 (n+20) (pushSlots root (pcAt j :: vs)) :=
    ⟨pa.mapped,pa.wide,pa.ready,pa.ip,q.frame.bank.same sp pa.mem⟩
  obtain ⟨t,pt,walk,kept,st,ans,mem⟩ := pushRestore (root := root)
    frame ((ka 13 (by decide)).trans q.keep) limit safe
  refine ⟨t,pt,pa.walk.join walk,kept,?_,ans.trans value,mem.trans pa.mem⟩
  have depth := q.sp
  have eq : stackPtr s + 40 = stackPtr root := by
    apply BitVec.eq_of_toNat_eq
    have := (stackPtr root).isLt
    rw [BitVec.toNat_add_of_lt] <;> simp only [show (40 : Word).toNat = 40 by rfl] <;> omega
  rw [st,sp,show (48 : Word) = 40 + 8 by decide,← BitVec.add_assoc,eq]

end JobChannel.HTTPS.Agent.ServiceElf.Transport
