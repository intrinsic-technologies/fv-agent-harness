import Harness.Proofs.ServiceHttpSetup
import Harness.Proofs.ProcessTransportRestore
import X86Proofs.Refine.Lemma.Norm

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
local notation "Fr" => Launch.Machine.Frame

def netState : Word := 0x10002f2c4

theorem inactive (x : BitVec 32) :
    (x + (-4#32)).toNat < (-2#32).toNat ↔ x ≠ 2 ∧ x ≠ 3 := by
  simp only [ne_eq]
  rw [BitVec.toNat_add,← BitVec.toNat_inj (x := x) (y := 2),
    ← BitVec.toNat_inj (x := x) (y := 3)]
  change (x.toNat + 4294967292) % 4294967296 < 4294967294 ↔ x.toNat ≠ 2 ∧ x.toNat ≠ 3
  have := x.isLt
  omega

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ} {j n : Nat} {vs : List Word}

theorem pushGuard (p : At s 0xcf6) (rd : DataReadable s netState 4) :
    let x := memLoad s.external netState 32
    ∃ t, CertPath s t (if x ≠ 2 ∧ x ≠ 3 then 0xdd1 else 0xd0a) ∧
      gpr t 3 = 0 ∧ Keep s t [0,3] := by
  let x := memLoad s.external netState 32
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := opcf6 p.wide) 0xcfc 0 (x.setWidth 64)
    (pinnedcf6 p.wide) ⟨p.ip,rd⟩ rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := opcfc p.wide) 0xcff 0
    ((dword a 0 + (-4#32)).setWidth 64) (pinnedcfc p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := opcff p.wide) 0xd01 3
    ((dword b 3 ^^^ dword b 3).setWidth 64) (pinnedcff p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd,ed⟩ := pc.plain (op := opd01 p.wide) 0xd04
    (pinnedd01 p.wide) pc.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pd.branch (op := opd04 p.wide) 0xdd1 0xd0a 2
    (pinnedd04 p.wide) pd.ip rfl rfl
  have va : dword a 0 = x := by unfold dword; rw [ga]; exact CoreTransfer.low32 _
  have vc : dword c 0 = x + (-4#32) := by
    unfold dword
    rw [gc,gb,va]
    exact CoreTransfer.low32 _
  have flag : CoreTransfer.status d = cmpSpec (dword c 0) (-2#32) := sameFlags ed.flags
  rw [CoreTransfer.cond,condHolds_2,flag,Refine.cmpSpec_CF,vc] at pt
  refine ⟨t,by simpa only [decide_eq_true_eq,inactive] using pt,?_,?_⟩
  · rw [gt,gd,gc,BitVec.xor_self]; rfl
  intro k free
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
  rw [gt,gd,gc,gb,ga]
  simp only [setReg,free.1,free.2,ite_false]

theorem certPushIdle [StackModel σ] [Separate σ] (p : Fr s 0xceb (n+5) (pcAt j :: vs))
    (rd : DataReadable s netState 4)
    (skip : memLoad s.external netState 32 ≠ 2 ∧ memLoad s.external netState 32 ≠ 3)
    (limit : (pcAt j).toNat < 0x100100000) (safe : SafeReturn (pcAt j)) :
    ∃ t, Fr t j 0 vs ∧ CertWalk s t ∧ Kept s t ∧ stackPtr t = stackPtr s + 8 ∧
      gpr t 0 = 0 ∧ Binary.Change s t ((stackPtr s).toNat-40) (stackPtr s).toNat := by
  obtain ⟨a,ha⟩ := certPushSaves p
  have low := ha.frame.bank.free.low
  have same := loadBefore ha.delta netState 32 (Nat.le_trans (by decide) low)
    (Nat.le_of_lt (stackPtr a).isLt)
  obtain ⟨b,pb,bx,kb⟩ := pushGuard ha.here (ha.delta.read rd)
  rw [same,ite_eq_left skip] at pb
  obtain ⟨c,pc,gc⟩ := pb.edit (op := opdd1 p.wide) 0xdd3 0
    ((dword b 3).setWidth 64) (pinneddd1 p.wide) pb.ip rfl rfl
  have sc : stackPtr c = stackPtr a := by
    change gpr c 4 = _
    rw [gc]
    exact kb 4 (by decide)
  have keep : gpr c 13 = gpr s 13 := by
    rw [gc]
    exact (kb 13 (by decide)).trans (ha.keep 13 (by decide))
  have bank := ha.frame.bank.same sc pc.mem
  have fc : Fr c 0xdd3 n _ := ⟨pc.mapped,p.wide,pc.ready,pc.ip,bank⟩
  obtain ⟨t,pt,wt,kept,sp,val,mem⟩ := pushRestore fc keep limit safe
  have depth := ha.sp
  refine ⟨t,pt,ha.cert.join (pc.walk.join wt),kept,?_,?_,?_⟩
  · rw [sp,sc,show (48 : Word) = 40 + 8 by decide,← BitVec.add_assoc]
    have eq : stackPtr a + 40 = stackPtr s := by
      apply BitVec.eq_of_toNat_eq
      have := (stackPtr s).isLt
      rw [BitVec.toNat_add_of_lt] <;> simp only [show (40 : Word).toNat = 40 by rfl] <;> omega
    rw [eq]
  · rw [val,gc,dword,bx]; rfl
  · exact (ha.delta.expand (by omega) (Nat.le_refl _)).then (.still (mem.trans pc.mem))

end JobChannel.HTTPS.Agent.ServiceElf.Transport
