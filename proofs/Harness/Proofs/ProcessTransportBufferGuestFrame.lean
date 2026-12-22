import Harness.Proofs.ProcessTransportBufferGuestDigits

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2600000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ServiceElf.Buffer.Certified
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu ServiceElf.Transport
open Launch.Machine (pushFrameStep textEnd srcEnd)
open ToolsArgs (CStringAt)

attribute [local instance] SiteScope.noFill

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    {s t u root origin : X86.State σ} {i j n : Nat} {ra v d base used cap src : Word}
    {xs : Bytes} {vs : List Word}

open Decimal (Slots Keeps num amount shifted)

variable [DataModel σ]

structure Prepared (s t : X86.State σ) (ra : Word) (n : Nat) : Prop where
  frame : Saved t 0x25d 2 []
  walk : CertWalk s t
  safe : srcEnd + 56 ≤ (stackPtr s).toNat → ProtectedWalk s t
  delta : Binary.Change s t ((stackPtr s).toNat - 40) (stackPtr s).toNat
  slots : Upper t (stackPtr s - 8) [gpr s 5,ra]
  saved : Keeps s t
  sp : (stackPtr t).toNat + 40 = (stackPtr s).toNat
  ptr : gpr t 7 = gpr s 7
  count : gpr t 2 = num (Http.decimal n).length
  start : (gpr t 6).toNat + (Http.decimal n).length + 19 = (stackPtr s).toNat
  data : Binary.ByteSource t (gpr t 6) (Http.decimal n)

omit [DataModel σ] in
theorem setup (h : At s 0x205) :
    ∃ t, ProtectedPath s t 0x229 ∧ stackPtr t = stackPtr s - 32 ∧
      gpr t 6 = stackPtr s + (-11#64) ∧ gpr t 8 = gpr s 6 ∧
      gpr t 1 = amount 0 ∧ gpr t 9 = 0xcccccccccccccccd ∧ gpr t 10 = 0x100000000 ∧
      Keep s t [1,4,5,6,8,9,10] := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op205 h.wide) 0x208 5
    (gpr s 4) (pinned205 h.wide) h.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op208 h.wide) 0x20c 4
    (gpr a 4 - 32) (pinned208 h.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op20c h.wide) 0x20f 8
    (gpr b 6) (pinned20c h.wide) pb.ip rfl rfl
  obtain ⟨e,pe,ge⟩ := pc.edit (op := op20f h.wide) 0x213 6
    (gpr c 5 + (-11#64)) (pinned20f h.wide) pc.ip rfl rfl
  obtain ⟨f,pf,gf⟩ := pe.edit (op := op213 h.wide) 0x215 1
    ((dword e 1 ^^^ dword e 1).setWidth 64) (pinned213 h.wide) pe.ip rfl rfl
  obtain ⟨g,pg,gg⟩ := pf.edit (op := op215 h.wide) 0x21f 9
    0xcccccccccccccccd (pinned215 h.wide) pf.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pg.edit (op := op21f h.wide) 0x229 10
    0x100000000 (pinned21f h.wide) pg.ip rfl rfl
  rw [BitVec.xor_self] at gf
  refine ⟨t,pt,?_,?_,?_,by rw [gt,gg,gf]; rfl,by rw [gt,gg]; rfl,by rw [gt]; rfl,?_⟩
  · change gpr t 4 = _
    rw [gt,gg,gf,ge,gc,gb,ga]; rfl
  · rw [gt,gg,gf,ge,gc,gb,ga]; rfl
  · rw [gt,gg,gf,ge,gc,gb,ga]; rfl
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
    rw [gt,gg,gf,ge,gc,gb,ga]
    simp only [setReg,hj.1,hj.2.1,hj.2.2.1,hj.2.2.2.1,hj.2.2.2.2.1,
      hj.2.2.2.2.2.1,hj.2.2.2.2.2.2,ite_false]

omit [DataModel σ] in
theorem setLength (h : At s 0x256) (count : gpr s 1 = amount i) (limit : i ≤ 7) :
    ∃ t, ProtectedPath s t 0x25d ∧ gpr t 2 = num i ∧ Keep s t [1,2] := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op256 h.wide) 0x25a 1
    ((gpr s 1).sshiftRight 32) (pinned256 h.wide) h.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.edit (op := op25a h.wide) 0x25d 2
    (gpr a 1) (pinned25a h.wide) pa.ip rfl rfl
  rw [count,shifted _ limit] at ga
  refine ⟨t,pt,by rw [gt,ga]; rfl,?_⟩
  intro j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
  rw [gt,ga]; simp only [setReg,hj.1,hj.2,ite_false]

variable [StackModel σ] [Separate σ]

theorem prepare (h : Saved s 0x204 7 [ra]) (value : gpr s 6 = num n)
    (bound : n ≤ 4194304) (room : Slots s) : ∃ t, Prepared s t ra n := by
  obtain ⟨a,push⟩ := ((savedAt h).site (pinned204 h.wide)).pushReg h.bank.room 0x205 5 1
    (op204 h.wide).step (op204 h.wide).writes rfl rfl rfl
  have pushCert := CertStep.ofStep (savedAt h) (op204 h.wide)
    ⟨h.rip,h.bank.room⟩ (pinned204 h.wide) (by decide) (by rw [push.rip]; decide) push.step
  obtain ⟨qa,da⟩ := pushFrameStep h push.step push.ready push.rip push.keep push.sp push.slot push.mem
  have store := Binary.store push.mem (Nat.le_trans h.bank.room.low MemoryLayout.limit_le)
  rw [← push.sp] at store
  have ch : Binary.Change s a (stackPtr a).toNat (stackPtr s).toNat :=
    store.expand (Nat.le_refl _) (Nat.le_of_eq (show (stackPtr a).toNat + 8 = _ from da.rsp))
  obtain ⟨b,pb,sb,ptr,val,cnt,factor,inc,kb⟩ := setup (savedAt qa)
  have dist : (stackPtr a).toNat + 8 = (stackPtr s).toNat := da.rsp
  have low : 0x100300000 ≤ (stackPtr a).toNat := qa.bank.free.low
  have top : (gpr b 6).toNat + 19 = (stackPtr s).toNat := by
    rw [ptr,show stackPtr a + (-11#64) = stackPtr a - 11 by rw [BitVec.sub_eq_add_neg]; rfl,
      BitVec.toNat_sub_of_le (by change 11 ≤ (stackPtr a).toNat; omega)]
    change (stackPtr a).toNat - 11 + 19 = _
    omega
  have off : (stackPtr b).toNat + 40 = (stackPtr s).toNat := by
    rw [sb,BitVec.toNat_sub_of_le (by change 32 ≤ (stackPtr a).toNat; omega)]
    change (stackPtr a).toNat - 32 + 40 = _
    omega
  have lim := (Decimal.width n bound).2
  have ch' := ch.then (.still pb.mem)
  rw [da.saved 6 (by decide),value] at val
  obtain ⟨c,res⟩ := digits pb.toAt val bound factor inc cnt (by unfold textEnd; omega)
    (fun x up down => ch'.write (room x (by omega) (by omega)).2)
  have digitCount := res.count
  rw [Nat.zero_add] at digitCount
  obtain ⟨t,pt,ct,kt⟩ := setLength res.pos digitCount lim
  have st : stackPtr t = stackPtr b := (kt 4 (by decide)).trans (res.saved 4 (by decide))
  have index := res.ptr
  have delta : Binary.Change s t ((stackPtr s).toNat - 40) (stackPtr s).toNat :=
    (ch'.expand (by omega) (Nat.le_refl _)).then
      ((res.delta.expand (by omega) (by omega)).then (.still pt.mem))
  have slot : Upper t (stackPtr a) [gpr s 5,ra] :=
    qa.bank.used.move (((Binary.Change.still pb.mem).then res.delta).then (.still pt.mem)) (by omega)
  have eq : stackPtr a = stackPtr s - 8 := by rw [← da.one,BitVec.add_sub_cancel]
  have free : Lower t (stackPtr t) 2 := by
    obtain ⟨x,avail,se⟩ := h.bank.free.reserve (n := 2) (i := 5)
    have same : stackPtr t = x := BitVec.eq_of_toNat_eq (by rw [st]; omega)
    rw [same]
    exact avail.move delta
  refine ⟨t,⟨pt.mapped,h.wide,pt.ready,pt.ip,free,True.intro⟩,
    (CertWalk.one pushCert).join (pb.walk.join (res.walk.join pt.walk)),?_,delta,by rw [← eq]; exact slot,
    ?_,by rw [st,off],?_,ct,by rw [kt 6 (by decide)]; omega,?_⟩
  · intro high
    have save := arrive pushCert (ProtectedWrite.stack ch (by omega)) push.rip
    exact save.join (pb.safe.join ((res.safe (by omega)).join pt.safe))
  · intro j hj ne
    have aux : ∀ j ∈ preserved, j ≠ 5 → j ∉ ([1,2] : List Reg) ∧ j ∉ Decimal.scratch ∧
        j ∉ ([1,4,5,6,8,9,10] : List Reg) ∧ j ∉ ([4] : List Reg) := by decide
    obtain ⟨ut,uc,ub,ua⟩ := aux j hj ne
    rw [kt j ut,res.saved j uc,kb j ub,da.saved j ua]
  · rw [kt 7 (by decide),res.saved 7 (by decide),kb 7 (by decide),da.saved 7 (by decide)]
  · rw [kt 6 (by decide)]
    refine ⟨?_,by rw [pt.mem]; exact res.data⟩
    intro i lt
    have size := (stackPtr s).isLt
    have atByte : (bump (gpr c 6) i).toNat = (gpr c 6).toNat + i := by
      rw [bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega
    exact delta.read (room _ (by rw [atByte]; omega) (by rw [atByte]; omega)).1

end JobChannel.HTTPS.Agent.ServiceElf.Buffer.Certified
