import Harness.Proofs.ServiceHttpCpu
import Harness.Proofs.ServiceSecureTrace
import Harness.Proofs.ServiceElfOpsUlib
import Harness.Proofs.ServiceLaunchFrame

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Clock
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure
open Launch.Machine (pushFrameStep textEnd)
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] [StackModel σ] [Separate σ]
    {s t u root : X86.State σ} {i j n : Nat} {ra v : Word} {vs : List Word}

omit [StackModel σ] [Separate σ] in
theorem reserve16 (b : Bank s (n+2) vs) (sp : stackPtr t = stackPtr s - 16)
    (mem : t.external = s.external) :
    ∃ x y, Bank t n (x :: y :: vs) := by
  have z : stackPtr t = stackPtr s - 8 - 8 := by rw [sp,BitVec.sub_sub]; rfl
  have ch : Binary.Change s t 0 0 := .still mem
  refine ⟨memLoad t.external (stackPtr t) 64, memLoad t.external (stackPtr t+8) 64,
    ⟨by rw [z]; exact b.free.2.2.2.2.2.2.move ch,?_,rfl,?_,rfl,?_⟩⟩
  · rw [z]; exact ch.read b.free.2.2.2.2.2.1
  · rw [z, BitVec.sub_add_cancel]; exact ch.read b.free.2.2.1
  · rw [z, BitVec.sub_add_cancel, BitVec.sub_add_cancel]
    exact b.used.move ch (Nat.zero_le _)

omit [StackModel σ] in
theorem pushedFrame (p : Fr s i (n+1) vs) (e : Pushed s t j v) :
    Fr t j n (v::vs) ∧ Descent s t 1 ∧
      Binary.Change s t ((stackPtr s).toNat-8) (stackPtr s).toNat := by
  obtain ⟨q,d⟩ := pushFrameStep p e.step e.ready e.rip e.keep e.sp e.slot e.mem
  have ch := Binary.store e.mem (Nat.le_trans p.bank.room.low MemoryLayout.limit_le)
  have size : (stackPtr t).toNat+8 = (stackPtr s).toNat := d.rsp
  exact ⟨q,d,ch.expand (by rw [← e.sp]; omega) (by rw [← e.sp]; exact Nat.le_of_eq size)⟩

omit [DataModel σ] [StackModel σ] [Separate σ] in
theorem setup (p : At s 0x165) :
    ∃ t, Http.Cpu.Path s t 0x170 ∧ stackPtr t = stackPtr s - 16 ∧
      gpr t 7 = stackPtr t ∧ gpr t 5 = stackPtr s ∧ Keep s t [4,5,7] := by
  obtain ⟨a,pa,ga⟩ := p.start.edit (op := op165 p.wide) 0x168 5 (gpr s 4)
    (pinned165 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op168 p.wide) 0x16c 4 (gpr a 4 - 16)
    (pinned168 p.wide) pa.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.edit (op := op16c p.wide) 0x170 7 (gpr b 5 + (-16#64))
    (pinned16c p.wide) pb.ip rfl rfl
  refine ⟨t,pt,?_,?_,?_,?_⟩
  · change gpr t 4 = gpr s 4 - 16
    rw [gt,gb,ga]; rfl
  · change gpr t 7 = gpr t 4
    rw [gt,gb,ga]
    change gpr s 4 + (-16#64) = gpr s 4 - 16
    rw [BitVec.sub_eq_add_neg]; rfl
  · rw [gt,gb,ga]; rfl
  · intro j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [gt,gb,ga]
    simp only [setReg,free.1,free.2.1,free.2.2,ite_false]

omit [DataModel σ] [StackModel σ] [Separate σ] in
theorem number (p : At s 0x269) :
    ∃ t, Http.Cpu.Path s t 0x279 ∧ stackPtr t = stackPtr s ∧
      gpr t 0 = 32 ∧ gpr t 7 = 1 ∧ gpr t 6 = gpr s 7 ∧ Keep s t [5,6,7,0] := by
  obtain ⟨a,pa,ga⟩ := p.start.edit (op := op269 p.wide) 0x26c 5 (gpr s 4)
    (pinned269 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op26c p.wide) 0x26f 6 (gpr a 7)
    (pinned26c p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op26f p.wide) 0x274 7 1
    (pinned26f p.wide) pb.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pc.edit (op := op274 p.wide) 0x279 0 32
    (pinned274 p.wide) pc.ip rfl rfl
  refine ⟨t,pt,?_,by rw [gt]; rfl,by rw [gt,gc]; rfl,by rw [gt,gc,gb,ga]; rfl,?_⟩
  · change gpr t 4 = _
    rw [gt,gc,gb,ga]; rfl
  · intro j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [gt,gc,gb,ga]
    simp only [setReg,free.1,free.2.1,free.2.2.1,free.2.2.2,ite_false]

structure Request (s t : X86.State σ) (ra : Word) : Prop where
  path : Walk s t
  pos : At t 0x279
  syscall : gpr t 0 = 32
  clockId : gpr t 7 = 1
  buf : gpr t 6 = stackPtr t + 8 + 8
  sp : stackPtr t + 8 + 8 + 8 + 8 + 8 = stackPtr s
  size : (stackPtr t).toNat + 40 = (stackPtr s).toNat
  bank : ∃ x y, Bank t 0 [stackPtr s - 8,pcAt 0x175,x,y,gpr s 5,ra]
  saved : ∀ r ∈ preserved, r ≠ 5 → gpr t r = gpr s r
  delta : Binary.Change s t ((stackPtr s).toNat-40) (stackPtr s).toNat
  slot₁ : DataWritable t (gpr t 6) 8
  slot₂ : DataWritable t (gpr t 6 + 8) 8

theorem ask (p : Fr s 0x164 5 [ra]) : ∃ t, Request s t ra := by
  have h : At s 0x164 := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨a,ea⟩ := (h.site (pinned164 p.wide)).pushReg p.bank.room 0x165 5 1
    (op164 p.wide).step (op164 p.wide).writes rfl rfl rfl
  obtain ⟨qa,da,ca⟩ := pushedFrame p ea
  obtain ⟨b,pb,sb,ptr,bp,kb⟩ := setup ⟨qa.mapped,qa.ready,qa.wide,qa.rip⟩
  obtain ⟨x,y,bank⟩ := reserve16 (n := 2) qa.bank sb pb.mem
  have qb : Fr b 0x170 2 [x,y,gpr s 5,ra] := ⟨pb.mapped,p.wide,pb.ready,pb.ip,bank⟩
  obtain ⟨c,ec⟩ := pb.toAt.call qb.bank.room 0x268 0x175 0xf3
    (pinned170 p.wide) rfl rfl (by decide)
  obtain ⟨qc,dc,cc⟩ := pushedFrame qb ec
  have hc : At c 0x268 := ⟨qc.mapped,qc.ready,qc.wide,qc.rip⟩
  obtain ⟨d,ed⟩ := (hc.site (pinned268 p.wide)).pushReg qc.bank.room 0x269 5 1
    (op268 p.wide).step (op268 p.wide).writes rfl rfl rfl
  obtain ⟨qd,dd,cd⟩ := pushedFrame qc ed
  obtain ⟨t,pt,st,nr,clk,ts,kt⟩ := number ⟨qd.mapped,qd.ready,qd.wide,qd.rip⟩
  have ab : stackPtr b + 8 + 8 = stackPtr a := by
    rw [sb,BitVec.add_assoc]; exact BitVec.sub_add_cancel _ _
  have arg : gpr t 6 = stackPtr b := by
    rw [ts,ed.keep 7 (by decide),ec.keep 7 (by decide),ptr]
  have r₁ : (stackPtr a).toNat + 8 = (stackPtr s).toNat := da.rsp
  have r₂ : (stackPtr b).toNat + 16 = (stackPtr a).toNat := by
    have low : 0x100300000 + 8 ≤ (stackPtr a).toNat := qa.bank.free.1
    rw [sb,BitVec.toNat_sub_of_le (by change 16 ≤ (stackPtr a).toNat; omega)]
    change (stackPtr a).toNat - 16 + 16 = _
    omega
  have r₃ : (stackPtr c).toNat + 8 = (stackPtr b).toNat := dc.rsp
  have r₄ : (stackPtr d).toNat + 8 = (stackPtr c).toNat := dd.rsp
  refine ⟨t,da.path.join (pb.walk.join (dc.path.join (dd.path.join pt.walk))),pt.toAt,
    nr,clk,by rw [arg,st,dd.one,dc.one],by rw [st,dd.one,dc.one,ab,da.one],
    by rw [st]; omega,⟨x,y,?_⟩,?_,?_,?_,?_⟩
  · have bank' := qd.bank.same st pt.mem
    rw [ec.keep 5 (by decide),bp,ea.sp] at bank'
    exact bank'
  · intro j hj ne
    have prop : ∀ r ∈ preserved, r ≠ 5 →
        r ∉ ([5,6,7,0] : List Reg) ∧ r ∉ ([4,5,7] : List Reg) ∧ r ∉ ([4] : List Reg) := by decide
    obtain ⟨t₀,b₀,a₀⟩ := prop j hj ne
    rw [kt j t₀,ed.keep j a₀,ec.keep j a₀,kb j b₀,ea.keep j a₀]
  · exact (((ca.expand (by omega) (Nat.le_refl _)).then (.still pb.mem)).then
      (cc.expand (by omega) (by omega))).then ((cd.expand (by omega) (by omega)).then (.still pt.mem))
  · rw [arg,sb,show stackPtr a - 16 = stackPtr a - 8 - 8 by rw [BitVec.sub_sub]; rfl]
    exact (Binary.Change.still (lo := 0) (hi := 0) pt.mem).write
      (cd.write (cc.write (qa.bank.free.2.2.2.2.1.of_external_eq pb.mem)))
  · rw [arg,sb,show stackPtr a - 16 = stackPtr a - 8 - 8 by rw [BitVec.sub_sub]; rfl,
      BitVec.sub_add_cancel]
    exact (Binary.Change.still (lo := 0) (hi := 0) pt.mem).write
      (cd.write (cc.write (qa.bank.free.2.1.of_external_eq pb.mem)))

end JobChannel.HTTPS.Agent.ServiceElf.Clock
