import Harness.Proofs.HighMainReadProtectedSpec
import Harness.Proofs.HighMainFrameProtectedSpec
import Harness.Proofs.HighMainCertPath

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops ServiceElf.Http.Cpu
open Code (headerAddress sizeAddress headerSize low flagByte)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s : Slot.CPU} {xs : Bytes}

private theorem tagTest (h : At s 0x4a24) (r : DataReadable s (headerAddress s) 1) :
    ∃ t, ProtectedPath s t (if memLoad s.external (headerAddress s) 8 = 0x10 then 0x4a2e else 0x4bfd)
      ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ga,f⟩ := (ProtectedPath.start h).plain (op := op4a24 h.wide) 0x4a28
    (pinned4a24 h.wide) ⟨h.ip,r⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op4a28 h.wide) 0x4bfd 0x4a2e 5
    (pinned4a28 h.wide) pa.ip rfl rfl
  have flags : CoreTransfer.status a = cmpSpec (memLoad s.external (headerAddress s) 8) 0x10 :=
    sameFlags f.flags
  rw [CoreTransfer.cond,condHolds_5,flags,cmpSpec_ZF] at pt
  simp only [Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,ite_not] at pt
  exact ⟨t,pt,gt.trans ga⟩

private theorem sizeTest (h : At s 0x4a2e) (r : DataReadable s (sizeAddress s) 4) :
    ∃ t, ProtectedPath s t (if (headerSize s).toNat ≠ 0 ∧ (headerSize s).toNat ≤ 0x200000 then
        0x4a48 else 0x4bfd) ∧ gpr t = setReg (gpr s) 12 ((headerSize s).setWidth 64) := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op4a2e h.wide) 0x4a32 12 ((headerSize s).setWidth 64)
    (pinned4a2e h.wide) ⟨h.ip,r⟩ rfl rfl
  have n : dword a 12 = headerSize s := by
    rw [dword,ga,setReg,ite_eq_left rfl,BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]
  obtain ⟨b,pb,gb,f⟩ := pa.plain (op := op4a32 h.wide) 0x4a35
    (pinned4a32 h.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.branch (op := op4a35 h.wide) 0x4bfd 0x4a3b 4
    (pinned4a35 h.wide) pb.ip rfl rfl
  have z : (CoreTransfer.status b).ZF = ((dword a 12 &&& dword a 12) == 0) := f.flags.2.2.2.1
  have zero : (headerSize s == 0) = true ↔ (headerSize s).toNat = 0 := by
    rw [beq_iff_eq,←BitVec.toNat_inj]; rfl
  simp only [CoreTransfer.cond,condHolds_4,z,BitVec.and_self,n,zero] at pc
  by_cases bad : (headerSize s).toNat = 0
  · rw [ite_eq_left bad] at pc
    rw [ite_eq_right (fun y => y.1 bad)]
    exact ⟨c,pc,gc.trans (gb.trans ga)⟩
  rw [ite_eq_right bad] at pc
  obtain ⟨d,pd,gd,g⟩ := pc.plain (op := op4a3b h.wide) 0x4a42
    (pinned4a3b h.wide) pc.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pd.branch (op := op4a42 h.wide) 0x4bfd 0x4a48 7
    (pinned4a42 h.wide) pd.ip rfl rfl
  have flags : CoreTransfer.status d = cmpSpec (dword c 12) 0x200000 := sameFlags g.flags
  have eq : dword c 12 = headerSize s := by rw [dword,gc,gb]; exact n
  rw [CoreTransfer.cond,condHolds_7,flags,Refine.cmpSpec_CF,cmpSpec_ZF,
    Refine.toNat_lt_or_beq,eq] at pt
  simp only [Bool.not_eq_true',decide_eq_false_iff_not,ite_not] at pt
  simp only [bad,ne_eq,not_false_eq_true,true_and]
  exact ⟨t,pt,gt.trans (gd.trans (gc.trans (gb.trans ga)))⟩

private theorem parse (h : At s 0x4a24) (r : DataReadable s (headerAddress s) 1)
    (q : DataReadable s (sizeAddress s) 4) {tag a b c d : UInt8}
    (data : Resident s.external (headerAddress s) [tag,a,b,c,d]) :
    ∃ t, ProtectedPath s t (if (Main.parseHeader [tag,a,b,c,d]).isSome then 0x4a48 else 0x4bfd) ∧
      Keep s t [12] ∧ (∀ n, Main.parseHeader [tag,a,b,c,d] = some n → (dword t 12).toNat = n) := by
  have value := resident8 data 0 (by simp)
  rw [bump_zero] at value
  change memLoad s.external (headerAddress s) 8 = tag.toBitVec at value
  have iff : tag.toBitVec = 0x10 ↔ tag = 0x10 := by
    constructor
    · intro eq; exact UInt8.toBitVec_inj.mp eq
    · intro eq; rw [eq]; rfl
  obtain ⟨u,pu,gu⟩ := tagTest h r
  simp only [value,iff] at pu
  by_cases valid : tag = 0x10
  case neg =>
    rw [ite_eq_right valid] at pu
    simp only [Main.parseHeader,valid,false_and,ite_false,Option.isSome_none, Bool.false_eq_true,
      reduceCtorEq,false_implies,implies_true,and_true]
    exact ⟨u,pu,fun i _ => congrFun gu i⟩
  rw [ite_eq_left valid] at pu
  have addr : sizeAddress u = bump (headerAddress s) [tag].length := by
    rw [sizeAddress,headerAddress,gu,bump,BitVec.add_assoc]; rfl
  have size : (headerSize u).toNat = read32 a b c d := by
    rw [headerSize,pu.mem,addr]
    exact resident32 (Resident.tail (d := [tag]) (b := [a,b,c,d]) data)
  have rd : DataReadable u (sizeAddress u) 4 := by
    rw [sizeAddress,gu]; exact q.of_external_eq pu.mem
  obtain ⟨t,pt,gt⟩ := sizeTest pu.toAt rd
  rw [size] at pt
  have out : (dword t 12).toNat = read32 a b c d := by
    rw [dword,gt,setReg,ite_eq_left rfl,BitVec.setWidth_setWidth_of_le _ (by decide),
      BitVec.setWidth_eq,size]
  refine ⟨t,?_,?_,?_⟩
  · rw [Main.parseHeader]
    by_cases ok : read32 a b c d ≠ 0 ∧ read32 a b c d ≤ 0x200000
    · have good : tag = 0x10 ∧ read32 a b c d ≠ 0 ∧ read32 a b c d ≤ 0x200000 := ⟨valid,ok⟩
      rw [ite_eq_left good]
      rw [ite_eq_left ok] at pt
      exact pu.join pt
    · have bad : ¬(tag = 0x10 ∧ read32 a b c d ≠ 0 ∧ read32 a b c d ≤ 0x200000) := fun h => ok h.2
      rw [ite_eq_right bad]
      rw [ite_eq_right ok] at pt
      exact pu.join pt
  · intro i off
    have ne : i ≠ 12 := by simpa using off
    rw [gt,gu,setReg,ite_eq_right ne]
  · intro n ok
    simp only [Main.parseHeader] at ok
    split at ok
    · cases ok; exact out
    · contradiction

private theorem parseFive (h : At s 0x4a24) (r : DataReadable s (headerAddress s) 1)
    (q : DataReadable s (sizeAddress s) 4) (size : xs.length = 5)
    (data : Resident s.external (headerAddress s) xs) :
    ∃ t, ProtectedPath s t (if (Main.parseHeader xs).isSome then 0x4a48 else 0x4bfd) ∧
      Keep s t [12] ∧ (∀ n, Main.parseHeader xs = some n → (dword t 12).toNat = n) := by
  match xs with
  | tag :: a :: b :: c :: d :: [] => exact parse h r q data
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ => simp at size

private theorem queryStart (h : At s 0x4a4c) :
    ∃ t, ProtectedPath s t 0x4a4f ∧ gpr t = setReg (gpr s) 8 0 := by
  obtain ⟨t,p,g⟩ := (ProtectedPath.start h).edit (op := op4a4c h.wide) 0x4a4f 8
    ((dword s 8 ^^^ dword s 8).setWidth 64) (pinned4a4c h.wide) h.ip rfl rfl
  rw [BitVec.xor_self] at g
  exact ⟨t,p,g⟩

private theorem eof (h : At s 0x4bc1) :
    ∃ t, ProtectedPath s t 0x4bd3 ∧ gpr t 13 =
      (if (gpr s 0 == 0) && (dword s 8 == 0) then 0 else 1) ∧ Keep s t [0,1,13] := by
  obtain ⟨a,pa,ga,f⟩ := (ProtectedPath.start h).plain (op := op4bc1 h.wide) 0x4bc4
    (pinned4bc1 h.wide) h.ip rfl rfl
  have first : cond a 5 = !(gpr s 0 == 0) := by
    have z : (CoreTransfer.status a).ZF = ((gpr s 0 &&& gpr s 0) == 0) := f.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self]
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op4bc4 h.wide) 0x4bc7 0
    (mergeGPR 8 (flagByte (cond a 5)) (gpr a 0)) (pinned4bc4 h.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc,g⟩ := pb.plain (op := op4bc7 h.wide) 0x4bca
    (pinned4bc7 h.wide) pb.ip rfl rfl
  have second : cond c 5 = !(dword s 8 == 0) := by
    have z : (CoreTransfer.status c).ZF = ((dword b 8 &&& dword b 8) == 0) := g.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_5,z,BitVec.and_self,dword,gb,ga]; rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op4bca h.wide) 0x4bcd 1
    (mergeGPR 8 (flagByte (cond c 5)) (gpr c 1)) (pinned4bca h.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge⟩ := pd.edit (op := op4bcd h.wide) 0x4bcf 1
    (mergeGPR 8 (low d 1 ||| low d 0) (gpr d 1)) (pinned4bcd h.wide) pd.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pe.edit (op := op4bcf h.wide) 0x4bd3 13
    ((low e 1).setWidth 64) (pinned4bcf h.wide) pe.ip rfl rfl
  refine ⟨t,pt,?_,?_⟩
  · have h1 : low d 1 = flagByte (!(dword s 8 == 0)) := by
      rw [low,gd,second]; exact setWidth_mergeGPR8 _ _
    have h0 : low d 0 = flagByte (!(gpr s 0 == 0)) := by
      rw [low,gd,gc,gb,first]; exact setWidth_mergeGPR8 _ _
    rw [gt,setReg,ite_eq_left rfl,low,ge,h1,h0,setReg,ite_eq_left rfl,setWidth_mergeGPR8]
    cases gpr s 0 == 0 <;> cases dword s 8 == 0 <;> rfl
  · intro i ok
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ok
    rw [gt,ge,gd,gc,gb,ga]
    simp only [setReg,ite_eq_right ok.1,ite_eq_right ok.2.1,ite_eq_right ok.2.2]

theorem protectedReadDispatch (frame : ProtectedFrame) : ProtectedReadDispatch := by
  intro root s key loop xs h here size data
  have high := h.ctx.stack
  have start := h.ctx.address (d := 52) (by decide)
  obtain ⟨a,ha,wa,budgetWalk⟩ := frame.saveBudget here
    (h.ctx.localPerm (n := 52) (len := 4) (by decide)).2 (by
      change 0x103ef1000 ≤ _
      omega)
  have ca := h.ctx.store (d := 52) ha wa (by decide)
  have budgetA : (Code.budget a).toNat = loop.remaining := by
    rw [Code.budget,wa.regs,readBack wa (by decide) (by decide),h.budget]
  have head := h.ctx.address (d := 46) (by decide)
  have dataA : Resident a.external (headerAddress a) xs := by
    rw [headerAddress,wa.regs]
    apply data.kept (Nat.le_refl _)
    intro i lt
    apply wa.change.other
    right
    unfold headerAddress
    rw [History.Machine.addr _ _ (by omega)]; omega
  obtain ⟨b,pb,kb,len⟩ := parseFive ha
    (ca.localPerm (n := 46) (len := 1) (by decide)).1
    (ca.localPerm (n := 45) (len := 4) (by decide)).1 size dataA
  have walk := budgetWalk.join pb.safe
  have stable : BelowQuery s b := by
    intro x bound
    rw [pb.mem]
    exact wa.change.other x (.inl (by omega))
  have cb := ca.kept pb.forget kb (by decide) (by decide)
  cases ok : Main.parseHeader xs with
  | none =>
    rw [ok] at pb
    exact ⟨b,walk,stable,cb,pb.toAt⟩
  | some n =>
    rw [ok] at pb
    have addr := cb.address (d := 41) (by decide)
    have stack := cb.stack
    obtain ⟨c,hc,wc,flagWalk⟩ := frame.saveFlag pb.toAt
      (cb.localPerm (n := 41) (len := 1) (by decide)).2 (by
        change 0x103ef1000 ≤ _
        omega)
    have cc := cb.store (d := 41) hc wc (by decide)
    obtain ⟨t,pt,gt⟩ := queryStart hc
    have ct := cc.path pt.forget (by rw [gt]; rfl) (by rw [gt]; rfl)
    have preserved : Keep s t [8,12] := by
      intro i ok
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ok
      rw [gt,setReg,ite_eq_right ok.1,wc.regs,kb i (by simp only [List.mem_singleton]; exact ok.2),wa.regs]
    have time := preserved 9 (by decide)
    have lenT : (dword t 12).toNat = n := by rw [dword,gt,wc.regs]; exact len _ ok
    have cap := (preserved.dword 14 (by decide)).trans h.cap
    have point := (preserved 15 (by decide)).trans h.query
    have range := Code.validSize ok
    have stable' : BelowQuery s t := by
      intro x bound
      rw [pt.mem,wc.change.other x (.inl (by omega))]
      exact stable x bound
    refine ⟨t,(walk.join flagWalk).join pt.safe,stable',
      ⟨ct,h.bound,?_,by rw [time,h.time],?_,?_,cap,point,lenT,range⟩,
      Code.Prefix.empty pt.toAt ?_ (show 0 < (dword t 12).toNat by omega)⟩
    · have lower := cb.address (d := 52) (by decide)
      have val : (Code.budget b).toNat = loop.remaining := by
        rw [Code.budget,pb.mem,kb 5 (by decide)]; exact budgetA
      have e := loadBefore wc.change (gpr b 5 + (-52#64)) 32 (by omega) (by omega)
      rw [Code.budget,pt.mem,gt]
      change (memLoad c.external (gpr c 5 + (-52#64)) 32).toNat = _
      rw [wc.regs,e]; exact val
    · rw [preserved.dword 10 (by decide),h.turn]
    · rw [Code.flag,pt.mem,gt]
      change memLoad c.external (gpr c 5 + (-41#64)) 8 = _
      rw [wc.regs,readBack wc (by decide) (by decide),kb 13 (by decide),wa.regs]
      exact h.unavailable
    · rw [Code.Port.used,dword,gt]; rfl

theorem protectedReadStopped : ProtectedReadStopped := by
  intro root s a b t key loop xs bs env h buf r bad
  have ct := (h.read r buf.small).ctx
  obtain ⟨atEnd,used⟩ := r.error bad
  obtain ⟨u,path,rc,regs⟩ := eof atEnd
  have ctx := ct.kept path.forget regs (by decide) (by decide)
  have index : (dword t 8).toNat = xs.length := used.trans buf.index.symm
  have empty : (dword t 8 == 0) = xs.isEmpty := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,←BitVec.toNat_inj,index,List.isEmpty_iff]
    exact List.length_eq_zero_iff
  rw [r.value,empty] at rc
  refine ⟨u,path.safe,path.mem,ctx.cleanup path.toAt ?_⟩
  rw [rc]; split <;> rfl

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
