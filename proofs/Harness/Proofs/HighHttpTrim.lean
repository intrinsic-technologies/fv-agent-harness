import Harness.Proofs.HighAdmitCleanLib
import Harness.Proofs.HighAdmitProtectedLength
import Harness.Proofs.HighHttpFieldName
import Harness.Proofs.ServiceObservableLibLength

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http Http.Cpu
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open Secure (globalEnd)
open ToolsArgs (libSpill CStringAt)
open Ulib (cByte)

variable {s t u : Slot.CPU} {x b : UInt8} {xs ys name tail : Bytes} {i j k n : Nat} {env : Origin}

structure TextStepCert (s t : Slot.CPU) (j : Nat) : Prop extends TextStep s t j where
  cert : Passage s t
  same : SameTransport s t

theorem TextStepCert.then (p : TextStepCert s t i) (q : TextStepCert t u j) :
    TextStepCert s u j :=
  ⟨p.toTextStep.then q.toTextStep,p.cert.join q.cert,p.same.trans q.same⟩

theorem TextStepCert.fromLocal (h : LocalPath s t j 0) : TextStepCert s t j :=
  ⟨.fromLocal h.toLocal,h.cert,h.same⟩

theorem TextStepCert.step (h : TextStepCert s t j) : Fragment env s t j [] :=
  ⟨Progress.walk h.cert h.same,h.here,h.sp,(h.delta.response (Nat.le_refl _)).widen (by omega),
    h.delta.rawWrites (by decide)⟩

theorem TextStepCert.ofStore {ptr : Word} (q : FrameAt s i) (a : At t j) (cert : CertStep s t)
    (st : PutBlock s t j ptr (0#8)) (left : lineBuf.toNat ≤ ptr.toNat)
    (right : ptr.toNat < afterLine) (away : ProtectedOffset j := by decide) : TextStepCert s t j := by
  have ch : Binary.Change s t ptr.toNat (ptr.toNat+1) := st.change
  have path := HighLines.bufferStep cert a.ip ch
    (Nat.le_trans right (by decide)) (Nat.le_trans (by decide) left) away
  exact ⟨.ofStore q a st left right,.fixed path,.above ch (Nat.le_trans (by decide) left)⟩

theorem splitLineCert (p : FrameAt s 0x1d04) (ptr : gpr s 12 = bump lineBuf name.length)
    (data : LineData s (name ++ 58 :: tail) ys k) :
    ∃ t, TextStepCert s t 0x1d09 ∧ gpr t = gpr s ∧ ValueAt t (gpr t 12 + 1) name tail := by
  have room := data.room
  rw [List.length_append,List.length_cons] at room
  have h := p.point.here
  have addr : gpr s 12 + 0 = bump lineBuf name.length := by
    rw [ptr]; exact BitVec.add_zero _
  have w := p.space.line.bytes name.length (by omega)
  have pos := p.space.line.address (i := name.length) (by omega)
  have low : Launch.Machine.textEnd ≤ lineBuf.toNat := by decide
  obtain ⟨t,a,st⟩ := h.store (op := op1d04 h.wide) 0x1d09 (bump lineBuf name.length) (0#8)
    w (by omega) (pinned1d04 h.wide) ⟨h.ip,by rw [← addr] at w; exact w⟩ rfl
    (by rw [← addr]; rfl)
  have next : (bump lineBuf name.length + 1).toNat = lineBuf.toNat + name.length + 1 := by
    have fit := p.space.line.bound
    rw [BitVec.toNat_add_of_lt] <;> simp only [show (1 : Word).toNat = 1 by rfl] <;> omega
  have right : (bump lineBuf name.length).toNat < afterLine := by unfold afterLine; omega
  have edge := CertStep.ofStep h (op1d04 h.wide)
    ⟨h.ip,by rw [← addr] at w; exact w⟩ (pinned1d04 h.wide)
    (by decide) (by rw [a.ip]; decide) st.next
  refine ⟨t,.ofStore p a edge st (by omega) right,st.regs,?_⟩
  rw [st.regs,ptr]
  refine ⟨terminateCString data.src st pos,?_,by omega,by unfold afterLine; omega⟩
  have src := data.src.src
  rw [List.append_assoc] at src
  have rem : ByteSource s (bump lineBuf name.length + 1) (tail ++ [0]) :=
    (src.cut (d := name)).drop (i := 1) (by simp)
  have fit := p.space.line.bound
  exact ⟨rem.higher st.change (by change (bump lineBuf name.length).toNat+1 ≤ _; omega)
    (by rw [List.length_append,List.length_singleton]; omega),
    fun bad => data.src.clean (List.mem_append.mpr (.inr (List.mem_cons_of_mem _ bad)))⟩

private theorem leadingTest (h : At s 0x1d14) (eax : dword s 0 = zx x) :
    ∃ t, ProtectedPath s t (if space x then 0x1d09 else 0x1d1e) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ga,e⟩ := (ProtectedPath.start h).plain (op := op1d14 h.wide) 0x1d17 (pinned1d14 h.wide) h.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.branch (op := op1d17 h.wide) 0x1d09 0x1d19 4
    (pinned1d17 h.wide) pa.ip rfl rfl
  have f : CoreTransfer.status a = cmpSpec (dword s 0) 9 := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF,eax] at pb
  rw [← zxSpace]
  cases tab : (zx x == 9) with
  | true => rw [tab] at pb; exact ⟨b,pb,gb.trans ga⟩
  | false =>
    rw [tab] at pb
    change ProtectedPath s b 0x1d19 at pb
    obtain ⟨c,pc,gc,ec⟩ := pb.plain (op := op1d19 h.wide) 0x1d1c (pinned1d19 h.wide) pb.ip rfl rfl
    obtain ⟨t,pt,gt⟩ := pc.branch (op := op1d1c h.wide) 0x1d09 0x1d1e 4
      (pinned1d1c h.wide) pc.ip rfl rfl
    have g : CoreTransfer.status c = cmpSpec (dword b 0) 32 := sameFlags ec.flags
    have val : dword b 0 = zx x := by rw [dword,gb,ga]; exact eax
    rw [CoreTransfer.cond,condHolds_4,g,cmpSpec_ZF,val] at pt
    exact ⟨t,pt,gt.trans (gc.trans (gb.trans ga))⟩

theorem leadingByteCert (h : At s 0x1d09) (str : CStringAt s (gpr s 12+1) xs) :
    ∃ t, ProtectedPath s t (if space (xs.headD 0) then 0x1d09 else 0x1d1e) ∧
      Keep s t [0,12,13] ∧ gpr t 12 = gpr s 12+1 ∧ gpr t 13 = gpr s 12 := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op1d09 h.wide) 0x1d0c 13
    (gpr s 12) (pinned1d09 h.wide) h.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op1d0c h.wide) 0x1d0f 12
    (gpr a 12 + 1) (pinned1d0c h.wide) pa.ip rfl rfl
  have addr : gpr b 13 + 1 = gpr s 12 + 1 + 0 := by
    rw [gb,ga]; exact (BitVec.add_zero _).symm
  have read := (cByte str).1.of_external_eq pb.mem
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op1d0f h.wide) 0x1d14 0
    ((memLoad b.external (gpr b 13+1) 8).setWidth 64)
    (pinned1d0f h.wide) ⟨pb.ip,by rw [← addr] at read; exact read⟩ rfl rfl
  have eax : dword c 0 = zx (xs.headD 0) := by
    rw [dword,gc,addr,pb.mem,(cByte str).2]; exact zxWord _
  obtain ⟨t,pt,gt⟩ := leadingTest pc.toAt eax
  refine ⟨t,pc.join pt,?_,by rw [gt,gc,gb,ga]; rfl,by rw [gt,gc,gb,ga]; rfl⟩
  intro j off
  rw [gt,gc,gb,ga]; simp at off; simp [setReg,off]

theorem leadingCert (h : At s 0x1d09) (v : ValueAt s (gpr s 12+1) name xs) :
    ∃ t, ProtectedPath s t 0x1d1e ∧ Keep s t [0,12,13] ∧ gpr t 13+1 = gpr t 12 ∧
      ValueAt t (gpr t 12) name (xs.dropWhile space) := by
  induction xs generalizing s with
  | nil =>
    obtain ⟨t,p,k,ptr,back⟩ := leadingByteCert h v.value
    exact ⟨t,p,k,by rw [ptr,back],by rw [ptr]; exact v.same p.mem⟩
  | cons c cs ih =>
    obtain ⟨a,p,k,ptr,back⟩ := leadingByteCert h v.value
    rw [List.headD_cons] at p
    cases ok : space c with
    | false =>
      rw [ok] at p
      exact ⟨a,p,k,by rw [ptr,back],by rw [ptr]; simpa [ok] using v.same p.mem⟩
    | true =>
      rw [ok] at p
      change ProtectedPath s a 0x1d09 at p
      obtain ⟨t,pt,kt,e,r⟩ := ih p.toAt (by rw [ptr]; exact v.drop p.mem)
      exact ⟨t,p.join pt,fun j ne => (kt j ne).trans (k j ne),e,by simpa [ok] using r⟩

theorem trimTestCert (h : At s 0x1d26) (len : (gpr s 0).toNat = xs.length)
    (small : xs.length < afterLine) :
    ∃ t, ProtectedPath s t (if xs = [] then 0x1d51 else 0x1d32) ∧ Keep s t [0,15] ∧
      gpr t 15 = gpr s 3 ∧ (xs ≠ [] → (gpr t 0).toNat = xs.length + 2) := by
  obtain ⟨a,pa,ga,ea⟩ := (ProtectedPath.start h).plain (op := op1d26 h.wide) 0x1d29
    (pinned1d26 h.wide) h.ip rfl rfl
  obtain ⟨b,pb,gb,eb⟩ := ProtectedPath.editEffect (op := op1d29 h.wide) pa 0x1d2c 15 (gpr a 3)
    (pinned1d29 h.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.branch (op := op1d2c h.wide) 0x1d51 0x1d2e 14
    (pinned1d2c h.wide) pb.ip rfl rfl
  have limit : afterLine < 2^63 := by decide
  have f : CoreTransfer.cond b 14 = decide (xs = []) := by
    have fb : CoreTransfer.status b = CoreTransfer.status a :=
      eb.agrees.agree .flags (by change _ ∉ [Component.reg 15,.rip]; decide) rfl
    have z : (CoreTransfer.status a).ZF = ((gpr s 0 &&& gpr s 0) == 0) := ea.flags.2.2.2.1
    have sign : (CoreTransfer.status a).SF = (gpr s 0 &&& gpr s 0).msb := ea.flags.2.2.2.2.1
    have ov : (CoreTransfer.status a).OF = false := ea.flags.2.2.2.2.2
    have pos : (gpr s 0).msb = false := by rw [BitVec.msb_eq_false_iff_two_mul_lt,len]; omega
    rw [CoreTransfer.cond,condHolds_14,fb,z,sign,ov,BitVec.and_self,pos,Bool.eq_iff_iff]
    simp [← BitVec.toNat_inj]; exact (show (gpr s 0).toNat = 0 ↔ xs = [] by rw [len,List.length_eq_zero_iff])
  rw [f] at pc
  by_cases empty : xs = []
  · rw [decide_eq_true empty] at pc
    rw [ite_eq_left empty]
    refine ⟨c,pc,?_,by rw [gc,gb,ga]; rfl,fun ne => (ne empty).elim⟩
    intro j off
    rw [gc,gb,ga]; simp at off; simp [setReg,off]
  rw [decide_eq_false empty] at pc
  rw [ite_eq_right empty]
  obtain ⟨t,pt,gt⟩ := pc.edit (op := op1d2e h.wide) 0x1d32 0 (gpr c 0+2)
    (pinned1d2e h.wide) pc.ip rfl rfl
  refine ⟨t,pt,?_,by rw [gt,gc,gb,ga]; rfl,?_⟩
  · intro j off
    rw [gt,gc,gb,ga]; simp at off; simp [setReg,off]
  · intro _
    rw [gt,gc,gb,ga]
    change (gpr s 0+2).toNat = _
    rw [BitVec.toNat_add_of_lt] <;> simp only [show (2 : Word).toNat = 2 by rfl] <;> omega

theorem trimLengthCert (q : FrameAt s 0x1d1e)
    (v : ValueAt s (gpr s 12) name xs) :
    ∃ t, LocalPath s t (if xs = [] then 0x1d51 else 0x1d32) 0 ∧
      (∀ j ∈ ([3,12,13,14] : List Reg), gpr t j = gpr s j) ∧
      gpr t 15 = gpr s 3 ∧ (xs ≠ [] → (gpr t 0).toNat = xs.length + 2) := by
  have h := q.point.here
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op1d1e h.wide) 0x1d21 7 (gpr s 12)
    (pinned1d1e h.wide) h.ip rfl rfl
  have sp : gpr a 4 = gpr s 4 := by rw [ga]; rfl
  obtain ⟨u,call⟩ := pa.forget.call sp q.point.bank.room 0xc8 0x1d26 0xffffe3a2
    (pinned1d21 h.wide) rfl rfl (by decide)
  have entry : Called s a u 0x1d21 0xc8 0x1d26 := ⟨pa.forget,sp,call⟩
  have f := entry.frame q.point.bank
  have dist : (stackPtr u).toNat + 8 = (stackPtr s).toNat := by
    rw [entry.sp]; exact pushNat q.point.bank
  have high := q.point.high
  have delta := Binary.store entry.store (Nat.le_trans q.point.bank.room.low MemoryLayout.limit_le)
  rw [← entry.sp] at delta
  have push : Binary.Change s u globalEnd (stackPtr s).toNat :=
    delta.expand (by omega) (Nat.le_of_eq dist)
  have addr : gpr u 7 = gpr s 12 := by rw [call.keep 7 (by decide),ga]; rfl
  have small := v.high
  have fit : afterLine ≤ globalEnd := by decide
  have cap : globalEnd < 2^64 := by decide
  have inputs : ∀ z : Slot.CPU, z.external = libSpill u → CStringAt z (gpr u 7) xs := by
    intro z e
    have ch := push.then ((librarySpill f.bank e).expand (by omega) (by omega))
    rw [addr]
    exact ⟨v.value.src.move ch (by rw [List.length_append,List.length_singleton]; omega)
      (by decide),v.value.clean⟩
  have layout := libraryLayout f (Nat.lt_of_lt_of_le (by decide) h.wide) Ulib.strlenFound
  have edge := CertStep.ofStep pa.toAt (op1d21 h.wide)
    ⟨pa.ip,(q.point.bank.same sp pa.mem).room⟩ (pinned1d21 h.wide)
    (by decide) (by rw [call.rip]; decide) call.step
  obtain ⟨b,ret,cert⟩ := protectedStrlenRetAbove (by
      have below := pushNat f.bank
      change globalEnd ≤ _
      omega) (by rw [entry.target]; decide)
      (f.site Ulib.strlenFound) layout inputs (by rw [entry.target]; decide)
  have spill := Binary.store call.mem
    (Nat.le_trans (q.point.bank.same sp pa.mem).room.low MemoryLayout.limit_le)
  rw [← call.sp] at spill
  have save := HighLines.stackStep edge call.rip spill (by change globalEnd ≤ _; omega)
  have ch := push.then ((librarySpill f.bank ret.mem).expand (by omega) (by omega))
  have here : At b 0x1d26 := ⟨q.point.toFrame.next ch (by decide),ret.ready,h.wide,
    ret.rip.trans f.bank.top⟩
  have kept := thenKept (singleKept call.keep) ret.saved
  have fixed : Kept s b := by
    intro j mem
    have off := (show ∀ j ∈ preserved, j ≠ 7 by decide) j mem
    rw [kept j mem,ga,setReg,ite_eq_right off]
  have spb : stackPtr b = stackPtr s := by rw [ret.sp,entry.sp,pushAddr,BitVec.sub_add_cancel]
  have step : LocalPath s b 0x1d26 0 :=
    ⟨⟨entry.walk.join ret.path.path,q.next here ch (by decide) spb (fixed 5 (by decide)),
      spb,fixed 5 (by decide),ch⟩,.fixed (pa.safe.join (save.join (CleanProtectedWalk.ofReturn cert ret)))⟩
  obtain ⟨t,pt,kt,left,index⟩ := trimTestCert (xs := xs) here
    (by rw [ret.value,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]) (by omega)
  refine ⟨t,step.later pt (kt 4 (by decide)) (kt 5 (by decide)),?_,
    left.trans (fixed 3 (by decide)),index⟩
  intro j mem
  have a := (show ∀ j ∈ ([3,12,13,14] : List Reg), j ∉ ([0,15] : List Reg) ∧ j ∈ preserved
    by decide) j mem
  exact (kt j a.1).trans (fixed j a.2)

theorem tailTestCert (h : At s 0x1d32) (val : ValueAt s (gpr s 12) name (xs++[b]))
    (prev : gpr s 13+1 = gpr s 12) (idx : (gpr s 0).toNat = xs.length+3) :
    ∃ t, ProtectedPath s t (if space b then 0x1d42 else 0x1d51) ∧ Keep s t [1] := by
  have src := val.value.src
  rw [List.append_assoc] at src
  have last := src.cut (d := xs)
  have read := last.read 0 (by simp)
  have byte := resident8 last.data 0 (by simp)
  rw [bump_zero,← tailAddress prev idx] at read byte
  change memLoad s.external (tailAddr s) 8 = b.toBitVec at byte
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op1d32 h.wide) 0x1d38 1
    ((memLoad s.external (tailAddr s) 8).setWidth 64) (pinned1d32 h.wide) ⟨h.ip,read⟩ rfl rfl
  have ecx : dword a 1 = zx b := by rw [dword,ga,byte]; exact zxWord _
  obtain ⟨c,pc,gc,ec⟩ := pa.plain (op := op1d38 h.wide) 0x1d3b (pinned1d38 h.wide) pa.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.branch (op := op1d3b h.wide) 0x1d42 0x1d3d 4
    (pinned1d3b h.wide) pc.ip rfl rfl
  have f : CoreTransfer.status c = cmpSpec (dword a 1) 32 := sameFlags ec.flags
  rw [CoreTransfer.cond,condHolds_4,f,cmpSpec_ZF,ecx] at pd
  rw [← zxSpace,Bool.or_comm]
  cases sp : (zx b == 32) with
  | true =>
    rw [sp] at pd
    refine ⟨d,pd,?_⟩
    intro j off
    rw [gd,gc,ga]; simp at off; simp [setReg,off]
  | false =>
    rw [sp] at pd
    obtain ⟨e,pe,ge,ee⟩ := pd.plain (op := op1d3d h.wide) 0x1d40 (pinned1d3d h.wide) pd.ip rfl rfl
    obtain ⟨t,pt,gt⟩ := pe.branch (op := op1d40 h.wide) 0x1d51 0x1d42 5
      (pinned1d40 h.wide) pe.ip rfl rfl
    have g : CoreTransfer.status e = cmpSpec (dword d 1) 9 := sameFlags ee.flags
    have x : dword d 1 = zx b := by rw [dword,gd,gc]; exact ecx
    rw [CoreTransfer.cond,condHolds_5,g,cmpSpec_ZF,x] at pt
    refine ⟨t,by cases tab : (zx b == 9) <;> rw [tab] at pt <;> exact pt,?_⟩
    intro j off
    rw [gt,ge,gd,gc,ga]; simp at off; simp [setReg,off]

theorem tailStoreCert (q : FrameAt s 0x1d42)
    (val : ValueAt s (gpr s 12) name (xs++[b]))
    (prev : gpr s 13+1 = gpr s 12) (idx : (gpr s 0).toNat = xs.length+3) :
    ∃ t, TextStepCert s t 0x1d48 ∧ gpr t = gpr s ∧ ValueAt t (gpr t 12) name xs := by
  have h := q.point.here
  have high := val.high
  have low := val.low
  rw [List.length_append,List.length_singleton] at high
  have fit : afterLine ≤ 2^64 := by decide
  have addr := tailAddress prev idx
  have pos : (bump (gpr s 12) xs.length).toNat = (gpr s 12).toNat + xs.length := by
    rw [bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega
  let i := (gpr s 12).toNat + xs.length - lineBuf.toNat
  have bound : i < 8193 := by unfold afterLine at high; unfold i; omega
  have w := q.space.line.bytes i bound
  have off := q.space.line.address bound
  have eq : bump lineBuf i = bump (gpr s 12) xs.length :=
    BitVec.eq_of_toNat_eq (by rw [off,pos]; unfold i; omega)
  rw [eq] at w
  have cut : Launch.Machine.textEnd ≤ lineBuf.toNat := by decide
  have left := Nat.le_trans (Nat.le_trans (Nat.le_add_right _ name.length) (Nat.le_add_right _ 1)) (Nat.le_trans low (Nat.le_add_right _ xs.length))
  rw [← pos] at left
  have right : (bump (gpr s 12) xs.length).toNat < afterLine := by rw [pos]; exact Nat.lt_trans (Nat.lt_succ_self _) (by rw [← Nat.add_assoc] at high; exact high)
  obtain ⟨t,a,st⟩ := h.store (op := op1d42 h.wide) 0x1d48 (bump (gpr s 12) xs.length) (0#8)
    w (Nat.le_trans cut left) (pinned1d42 h.wide) ⟨h.ip,by rw [← addr] at w; exact w⟩ rfl
    (by rw [← addr]; rfl)
  have edge := CertStep.ofStep h (op1d42 h.wide)
    ⟨h.ip,by rw [← addr] at w; exact w⟩ (pinned1d42 h.wide)
    (by decide) (by rw [a.ip]; decide) st.next
  refine ⟨t,.ofStore q a edge st left right,st.regs,?_⟩
  rw [st.regs]
  exact ⟨⟨val.nameData.src.move st.change (by rw [List.length_append,List.length_singleton]; rw [pos]; exact Nat.le_trans low (Nat.le_add_right _ _))
    (Nat.le_of_lt (bump (gpr s 12) xs.length).isLt),val.nameData.clean⟩,
    terminateCString val.value st pos,low,by rw [← pos]; exact right⟩

theorem tailDecCert (h : At s 0x1d48) (idx : (gpr s 0).toNat = xs.length+3) :
    ∃ t, ProtectedPath s t (tailPC xs) ∧ Keep s t [0] ∧ (gpr t 0).toNat = xs.length+2 := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op1d48 h.wide) 0x1d4b 0 (gpr s 0-1)
    (pinned1d48 h.wide) h.ip rfl rfl
  obtain ⟨b,pb,gb,e⟩ := pa.plain (op := op1d4b h.wide) 0x1d4f (pinned1d4b h.wide) pa.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.branch (op := op1d4f h.wide) 0x1d32 0x1d51 7
    (pinned1d4f h.wide) pb.ip rfl rfl
  have dec : (gpr a 0).toNat = xs.length+2 := by
    rw [ga]
    change (gpr s 0-1).toNat = _
    rw [BitVec.toNat_sub_of_le (by change 1 ≤ (gpr s 0).toNat; omega),idx]
    rfl
  have f : CoreTransfer.status b = cmpSpec (gpr a 0) 2 := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_7,f,Refine.cmpSpec_CF,cmpSpec_ZF,Refine.toNat_lt_or_beq,dec] at pt
  change ProtectedPath s t (if !decide (xs.length+2 ≤ 2) then 0x1d32 else 0x1d51) at pt
  have eq : xs.length+2 ≤ 2 ↔ xs = [] := by rw [← List.length_eq_zero_iff]; omega
  have site : (if !decide (xs.length+2 ≤ 2) then 0x1d32 else 0x1d51 : Nat) = tailPC xs := by
    simp only [eq]; simp [tailPC]
  rw [site] at pt
  refine ⟨t,pt,?_,by rw [gt,gb]; exact dec⟩
  intro j off
  rw [gt,gb,ga]; simp at off; simp [setReg,off]

theorem trailingCert (q : FrameAt s (tailPC xs))
    (v : ValueAt s (gpr s 12) name xs.reverse) (prev : gpr s 13+1 = gpr s 12)
    (idx : xs ≠ [] → (gpr s 0).toNat = xs.length+2) :
    ∃ t, TextStepCert s t 0x1d51 ∧ Keep s t [0,1] ∧
      ValueAt t (gpr t 12) name (xs.dropWhile space).reverse := by
  induction xs generalizing s with
  | nil =>
    have p : LocalPath s s 0x1d51 0 := .path q (ProtectedPath.start q.point.here) rfl rfl
    exact ⟨s,.fromLocal p,fun _ _ => rfl,v⟩
  | cons b xs ih =>
    have a : (gpr s 0).toNat = xs.reverse.length+3 := by
      rw [idx (by simp),List.length_reverse]; rfl
    rw [List.reverse_cons] at v
    obtain ⟨u,pu,ku⟩ := tailTestCert q.point.here v prev a
    have start := TextStepCert.fromLocal (LocalPath.path (k := 0) q pu (ku 4 (by decide)) (ku 5 (by decide)))
    have val : ValueAt u (gpr u 12) name (xs.reverse++[b]) := by
      rw [ku 12 (by decide)]; exact v.same pu.mem
    cases test : space b with
    | false =>
      rw [test] at start
      refine ⟨u,start,fun j off => ku j (fun mem => off (List.mem_cons_of_mem _ mem)),?_⟩
      simpa [test] using val
    | true =>
      rw [test] at start
      have prev' : gpr u 13+1 = gpr u 12 := by rw [ku 13 (by decide),ku 12 (by decide),prev]
      have idx' : (gpr u 0).toNat = xs.reverse.length+3 := by rw [ku 0 (by decide),a]
      obtain ⟨w,st,gw,data⟩ := tailStoreCert start.here val prev' idx'
      obtain ⟨z,pz,kz,dec⟩ := tailDecCert (xs := xs) st.here.point.here
        (by rw [gw,idx',List.length_reverse])
      have last := TextStepCert.fromLocal
        (LocalPath.path (k := 0) st.here pz (kz 4 (by decide)) (kz 5 (by decide)))
      have value : ValueAt z (gpr z 12) name xs.reverse := by
        rw [kz 12 (by decide)]; exact data.same pz.mem
      have back : gpr z 13+1 = gpr z 12 := by
        rw [kz 13 (by decide),kz 12 (by decide),gw,prev']
      obtain ⟨t,step,k,result⟩ := ih last.here value back (fun _ => dec)
      refine ⟨t,start.then (st.then (last.then step)),?_,by simpa [test] using result⟩
      intro j off
      rw [k j off,kz j (by simp at off; simp [off]),gw,ku j (by simp at off; simp [off])]

theorem trimCert (q : FrameAt s 0x1d09)
    (v : ValueAt s (gpr s 12+1) name xs) :
    ∃ t, TextStepCert s t 0x1d51 ∧ gpr t 15 = gpr s 3 ∧ gpr t 14 = gpr s 14 ∧
      gpr t 13+1 = gpr t 12 ∧ ValueAt t (gpr t 12) name (trimField xs) := by
  obtain ⟨a,pa,ka,prev,va⟩ := leadingCert q.point.here v
  have start := LocalPath.path (k := 0) q pa (ka 4 (by decide)) (ka 5 (by decide))
  obtain ⟨b,pb,kb,ptr,idx⟩ := trimLengthCert start.here va
  let ys := (xs.dropWhile space).reverse
  have eq : ys = [] ↔ xs.dropWhile space = [] := by simp [ys]
  have h : FrameAt b (tailPC ys) := by simp only [tailPC,eq]; exact pb.here
  have data : ValueAt b (gpr b 12) name ys.reverse := by
    rw [kb 12 (by decide)]; simpa [ys] using va.localStep pb.toLocal
  have back : gpr b 13+1 = gpr b 12 := by rw [kb 13 (by decide),kb 12 (by decide),prev]
  obtain ⟨t,pt,kt,result⟩ := trailingCert h data back (by
    intro ne
    rw [idx (fun e => ne (eq.mpr e))]
    simp [ys])
  exact ⟨t,(TextStepCert.fromLocal (start.then pb)).then pt,
    by rw [kt 15 (by decide),ptr,ka 3 (by decide)],
    by rw [kt 14 (by decide),kb 14 (by decide),ka 14 (by decide)],
    by rw [kt 13 (by decide),kt 12 (by decide),back],result⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
