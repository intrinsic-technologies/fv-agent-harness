import Harness.Proofs.HighMainWriteProtectedSpec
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
open ServiceElf.Ops Http.Cpu
open Code
open Code.Reply (Loop)
open Launch.Machine (srcEnd)
open History.Machine (batchPtr)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s origin : X86.State σ} [DataModel σ] [Separate σ] {k : Nat} {x : Word}

omit [Separate σ] [DataModel σ] in
private theorem beginLoop (h : At s 0x4b1a) :
    ∃ t, ProtectedPath s t 0x4b20 ∧ Loop s t (sizeAddress s) 0 := by
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op4b1a h.wide) 0x4b1e 0
    (sizeAddress s) (pinned4b1a h.wide) h.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.edit (op := op4b1e h.wide) 0x4b20 1
    ((dword a 1 ^^^ dword a 1).setWidth 64) (pinned4b1e h.wide) pa.ip rfl rfl
  rw [BitVec.xor_self] at gt
  refine ⟨t,pt,pt.toAt,by rw [gt]; rfl,by rw [gt,ga,bump_zero]; rfl,?_⟩
  intro i ok
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ok
  rw [gt,ga]
  simp only [setReg,ite_eq_right ok.1,ite_eq_right ok.2.1]

private theorem digit (stores : ProtectedFrame) (h : Loop origin s x k) (lt : k < 4)
    (space : WritableRange s x 4) (above : srcEnd ≤ x.toNat) :
    ∃ t, ProtectedWalk s t ∧ Loop origin t x (k+1) ∧
      Binary.Change s t (bump x k).toNat ((bump x k).toNat+1) ∧
      PhysicalMemory.read t.external (bump x k) = some (ofLength (dword origin 9) k) := by
  have start := h.here
  rw [ite_eq_left lt] at start
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start start).edit (op := op4b20 start.wide) 0x4b23 2
    ((dword s 9).setWidth 64) (pinned4b20 start.wide) start.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op4b23 start.wide) 0x4b25 2
    (((dword a 2) >>> shiftCount 32 (octet a 1)).setWidth 64)
    (pinned4b23 start.wide) pa.ip rfl rfl
  have ptr : gpr b 0 + 0#64 = bump x k := by
    rw [gb,ga,BitVec.add_zero]; exact h.addr
  have shift : shiftCount 32 (octet a 1) = k*8 := by
    have cx : gpr a 1 = shiftWord k := by rw [ga]; exact h.shift
    rw [octet,cx,shift_count lt]
  have data : dword a 2 = dword origin 9 := by
    rw [dword,ga,setReg,ite_eq_left rfl,BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]
    exact h.keep.dword _ (by decide)
  have byte : UInt8.ofBitVec (octet b 2) = ofLength (dword origin 9) k := by
    rw [octet,gb,shift,data]; exact length_byte _ _
  have place := space.address lt
  obtain ⟨c,pc,st,cert⟩ := stores.storeLengthByte pb.toAt (by
    rw [ptr]; exact (space.bytes k lt).of_external_eq pb.mem) (by rw [ptr,place]; omega)
  rw [ptr] at st
  obtain ⟨d,pd,gd⟩ := (ProtectedPath.start pc).edit (op := op4b27 start.wide) 0x4b2b 1
    (gpr c 1 + 8) (pinned4b27 start.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge⟩ := pd.edit (op := op4b2b start.wide) 0x4b2e 0
    (gpr d 0 + 1) (pinned4b2b start.wide) pd.ip rfl rfl
  obtain ⟨f,pf,gf,z⟩ := pe.plain (op := op4b2e start.wide) 0x4b32
    (pinned4b2e start.wide) pe.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pf.branch (op := op4b32 start.wide) 0x4b20 0x4b34 5
    (pinned4b32 start.wide) pf.ip rfl rfl
  have old : gpr c 1 = shiftWord k := by rw [st.regs,gb,ga]; exact h.shift
  have cx : gpr e 1 = shiftWord (k+1) := by rw [ge,gd,old]; exact next_shift _
  have flags : CoreTransfer.status f = cmpSpec (gpr e 1) 32 := sameFlags z.flags
  rw [CoreTransfer.cond,condHolds_5,flags,cmpSpec_ZF,cx,back_edge lt] at pt
  simp only [decide_eq_true_eq] at pt
  refine ⟨t,pb.safe.join (cert.join pt.safe),⟨pt.toAt,by rw [gt,gf]; exact cx,?_,?_⟩,
    ((Binary.Change.still pb.mem).then st.change).then (.still pt.mem),?_⟩
  · have addr : gpr d 0 = bump x k := by rw [gd,st.regs,gb,ga]; exact h.addr
    rw [gt,gf,ge,addr,bump_add]; rfl
  · intro i ok
    have keep := h.keep _ ok
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ok
    rw [gt,gf,ge,gd,st.regs,gb,ga]
    simp only [setReg,ite_eq_right ok.1,ite_eq_right ok.2.1,ite_eq_right ok.2.2,keep]
  · rw [pt.mem,←byte]
    have store : PutByte b c 0x4b27 (bump x k) (octet b 2) :=
      ⟨st.next,st.ready,st.rip,st.regs,st.mem,st.access⟩
    exact store.read

private theorem encodeWord (f : ProtectedFrame) (h : At s 0x4b1a) (space : WritableRange s (sizeAddress s) 4)
    (above : srcEnd ≤ (sizeAddress s).toNat) :
    ∃ t, ProtectedWalk s t ∧ At t 0x4b34 ∧ Keep s t [0,1,2] ∧
      Binary.Change s t (sizeAddress s).toNat ((sizeAddress s).toNat+4) ∧
      Resident t.external (sizeAddress s) (le32 (dword s 9).toNat) := by
  let x := sizeAddress s
  let data := le32 (dword s 9).toNat
  have addr {i : Nat} (lt : i < 4) : (bump x i).toNat = x.toNat + i := space.address lt
  suffices ∀ n, n ≤ 4 → ∃ t, ProtectedWalk s t ∧ Loop s t x n ∧
      Binary.Change s t x.toNat (x.toNat+n) ∧
      ∀ i, ∀ hi : i < data.length, i < n → PhysicalMemory.read t.external (bump x i) = some data[i] by
    obtain ⟨t,path,post,ch,mem⟩ := this 4 (Nat.le_refl _)
    exact ⟨t,path,post.here,post.keep,ch,fun i hi => mem i hi hi⟩
  intro n
  induction n with
  | zero =>
    intro _
    obtain ⟨a,path,loop⟩ := beginLoop h
    exact ⟨a,path.safe,loop,.still path.mem,fun i _ no => False.elim (Nat.not_lt_zero _ no)⟩
  | succ n ih =>
    intro limit
    obtain ⟨a,path,now,ch,mem⟩ := ih (Nat.le_of_succ_le limit)
    obtain ⟨b,walk,post,delta,value⟩ := digit f now limit (space.move ch) above
    have off := addr (i := n) limit
    refine ⟨b,path.join walk,post,(ch.expand (Nat.le_refl _) (by omega)).then
      (delta.expand (by omega) (by omega)),?_⟩
    intro i hi lt
    by_cases last : i = n
    · subst i
      exact value.trans (congrArg some (digitValue _ hi))
    rw [delta.other]
    · exact mem _ hi (by omega)
    · left; rw [addr (by omega)]; omega

private theorem encodeHeader (f : ProtectedFrame) (h : At s 0x4b16) (space : WritableRange s (headerAddress s) 5)
    (above : srcEnd ≤ (headerAddress s).toNat) :
    ∃ t, ProtectedWalk s t ∧ At t 0x4b34 ∧ Keep s t [0,1,2] ∧
      Binary.Change s t (headerAddress s).toNat ((headerAddress s).toNat+5) ∧
      Resident t.external (headerAddress s) (0x11 :: le32 (dword s 9).toNat) := by
  have w := space.bytes 0 (by decide)
  rw [bump_zero] at w
  obtain ⟨a,ha,store,cert⟩ := f.storeReplyTag h w above
  have tail : sizeAddress a = bump (headerAddress s) 1 := by
    rw [sizeAddress,store.regs,bump,headerAddress,BitVec.add_assoc]; rfl
  have inside : (sizeAddress a).toNat = (headerAddress s).toNat + 1 := by
    rw [tail,space.address (by decide)]
  have upper := space.bound
  have room : WritableRange a (sizeAddress a) 4 := by
    rw [tail]; exact (space.move store.change).slice (by decide) (by omega)
  obtain ⟨t,path,here,keep,ch,body⟩ := encodeWord f ha room (by omega)
  have tag : Resident a.external (headerAddress s) [0x11] := store.bytes (by decide) rfl (by decide)
  have tag' := ch.resident tag (by rw [inside]; exact Nat.le_refl _) (by omega)
  rw [dword,store.regs,tail] at body
  have delta : Binary.Change s a (headerAddress s).toNat ((headerAddress s).toNat+1) := store.change
  exact ⟨t,cert.join path,here,fun i off => (keep _ off).trans (congrFun store.regs _),
    (delta.expand (Nat.le_refl _) (by omega)).then (ch.expand (by omega) (by omega)),tag'.append body⟩

end

variable {root s u : Slot.CPU} {key : Option Bytes} {loop : Main.Loop} {batch : Bytes}

private theorem encode (f : ProtectedFrame) (h : Output root s key loop) (here : At s 0x4b16)
    (ptr : gpr s 8 = batchPtr) (size : (dword s 9).toNat = batch.length)
    (lim : batch.length ≤ 0x100000) (data : Resident s.external batchPtr batch) :
    ∃ t, ProtectedWalk s t ∧ Stable s t ∧ At t 0x4b34 ∧ WriteBuffer root t key loop batch ∧
      Resident t.external (headerAddress t) (_root_.JobChannel.Harness.Frame.reply batch).header := by
  have start := h.ctx.address (d := 46) (by decide)
  change (headerAddress s).toNat = _ at start
  have stack := h.ctx.stack
  have range : WritableRange s (headerAddress s) 5 := by
    refine ⟨Nat.le_trans (by decide : endText ≤ 0x103ef1000) (by omega),by omega,?_⟩
    intro i lt
    have len := History.Machine.addr (headerAddress s) i (by omega)
    exact h.ctx.history.layout.write (.inr (by omega))
  have high : srcEnd ≤ (headerAddress s).toNat := by change 0x103ef1000 ≤ _; omega
  obtain ⟨t,path,atEnd,keep,ch,head⟩ := encodeHeader f here range high
  have ctx := h.ctx.stackWrite ch atEnd.mapped (keep _ (by decide)) (keep _ (by decide)) high
    (by rw [←h.ctx.base.dist]; omega)
  have delta := asDelta ch atEnd.mapped
  have localWord (n d : Nat) (ok : (n,d) = (64,64) ∨ (n,d) = (64,72) ∨ (n,d) = (8,41)) :
      memLoad t.external (gpr t 5 + -BitVec.ofNat 64 d) n =
        memLoad s.external (gpr s 5 + -BitVec.ofNat 64 d) n := by
    rw [keep _ (by decide)]
    simp only [Prod.mk.injEq] at ok
    have := h.ctx.address (d := d) (by omega)
    exact delta.load _ _ (by omega) (by intro j l r; omega)
  rw [size] at head
  have ht : headerAddress t = headerAddress s := by rw [headerAddress,keep _ (by decide)]; rfl
  have stable : Stable s t := fun x hx => ch.other x (.inl (by omega))
  exact ⟨t,path,stable,atEnd,⟨⟨ctx,by rw [keep.dword _ (by decide),h.credit],h.limit,
    by rw [began,localWord 64 64 (by decide)]; exact h.time,
    by rw [turns,localWord 64 72 (by decide)]; exact h.turn,h.bound,
    by rw [flag,localWord 8 41 (by decide)]; exact h.unavailable,
    (keep _ (by decide)).trans h.query,(keep.dword _ (by decide)).trans h.cap,
    (keep _ (by decide)).trans h.status⟩,(keep _ (by decide)).trans ptr,
    by rw [keep.dword _ (by decide),size],
    ch.resident data (by change 0x1003666b0 + _ ≤ _; omega) (by omega)⟩,by rw [ht]; exact head⟩

private theorem resetIndex {i : Nat} (buf : WriteBuffer root s key loop batch)
    (path : ProtectedPath s u i) (regs : gpr u = setReg (gpr s) 10 0) :
    WriteBuffer root u key loop batch := by
  have keep : Kept s u := by
    intro j hj
    rw [regs,setReg,ite_eq_right ((show ∀ j ∈ preserved, j ≠ 10 by decide) j hj)]
  have ctx := buf.output.ctx.path path.forget (by rw [regs]; rfl) (keep _ (by decide))
  exact ⟨buf.output.move ctx (keep _ (by decide)) keep (fun _ _ => by rw [path.mem]),
    by rw [regs]; exact buf.ptr,by rw [dword,regs]; exact buf.size,
    by rw [path.mem]; exact buf.data⟩

theorem protectedWriteSetup (f : ProtectedFrame) : ProtectedWriteSetup := by
  constructor
  · intro root s key loop batch buf here lim
    obtain ⟨t,path,stable,atEnd,out,head⟩ :=
      encode f buf.output here buf.ptr buf.size lim buf.data
    obtain ⟨u,init,regs⟩ := (ProtectedPath.start atEnd).edit (op := op4b34 atEnd.wide) 0x4b37 10
      ((dword t 10 ^^^ dword t 10).setWidth 64) (pinned4b34 atEnd.wide) atEnd.ip rfl rfl
    rw [BitVec.xor_self] at regs
    refine ⟨u,path.join init.safe,fun x hx => by rw [init.mem]; exact stable x hx,
      resetIndex out init regs,init.toAt,by rw [Port.used,dword,regs]; rfl,?_⟩
    change Resident u.external (gpr u 5 + (-46#64)) _
    rw [init.mem,regs]
    exact head
  · intro root s key loop batch buf here
    obtain ⟨u,init,regs⟩ := (ProtectedPath.start here).edit (op := op4b69 here.wide) 0x4b6c 10
      ((dword s 10 ^^^ dword s 10).setWidth 64) (pinned4b69 here.wide) here.ip rfl rfl
    rw [BitVec.xor_self] at regs
    exact ⟨u,init,resetIndex buf init regs,by rw [Port.used,dword,regs]; rfl⟩

theorem ProtectedWriteSetup.toWriteSetup (setup : ProtectedWriteSetup) : WriteSetup := by
  constructor
  · intro root s key loop batch buf here lim
    obtain ⟨t,path,result⟩ := setup.header buf here lim
    exact ⟨t,path.walk,result⟩
  · intro root s key loop batch buf here
    obtain ⟨t,path,result⟩ := setup.body buf here
    exact ⟨t,path.toCertPath,result⟩

theorem writeSetup (f : ProtectedFrame) : WriteSetup := (protectedWriteSetup f).toWriteSetup

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
