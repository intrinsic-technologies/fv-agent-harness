import Harness.Proofs.HighMainRejectErasePath
import Harness.Proofs.ServiceObservableRetryEraseOps
import Harness.Proofs.HighMainCertPath

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain.Erase
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open Launch.Machine (Wiping nextPc selectPc textEnd)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

attribute [local instance] SiteScope.noFill

variable {s origin : Slot.CPU} {x : Word} {i n : Nat} {vs : List Word}

theorem enterErase (p : Launch.Machine.Frame s 0x18cd 0 vs)
    (dst : gpr s 7 = x) (len : (gpr s 6).toNat = n) (pos : 0 < n) :
    ∃ t, ProtectedPath s t 0x18d7 ∧ Wiping s x n vs 0 t := by
  have h : At s 0x18cd := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op18cd p.wide) 0x18d0 5 (gpr s 4)
    (pinned18cd p.wide) p.rip rfl rfl
  obtain ⟨b,pb,gb,eb⟩ := pa.plain (op := op18d0 p.wide) 0x18d3
    (pinned18d0 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.branch (op := op18d3 p.wide) 0x18e3 0x18d5 4
    (pinned18d3 p.wide) pb.ip rfl rfl
  have nz : cond b 4 = false := by
    have z : (CoreTransfer.status b).ZF = ((gpr a 6 &&& gpr a 6) == 0) := eb.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self,beq_eq_false_iff_ne,ga]
    change gpr s 6 ≠ 0
    intro bad
    rw [bad] at len
    change 0 = n at len
    omega
  rw [nz] at pc
  obtain ⟨t,pt,gt⟩ := pc.edit (op := op18d5 p.wide) 0x18d7 0
    ((dword c 0 ^^^ dword c 0).setWidth 64) (pinned18d5 p.wide) pc.ip rfl rfl
  have saved : Keep s t [0,5] := by
    intro j off
    simp at off
    rw [gt,gc,gb,ga]
    simp [setReg,off.1,off.2]
  have frame : Launch.Machine.Frame t (nextPc n 0) 0 vs := by
    rw [nextPc,ite_eq_right (Nat.ne_of_lt pos)]
    exact ⟨pt.mapped,p.wide,pt.ready,pt.ip,p.bank.same (saved 4 (by decide)) pt.mem⟩
  exact ⟨t,pt,frame,saved,fun _ => by rw [gt,BitVec.xor_self]; rfl,
    (saved 7 (by decide)).trans dst,by rw [saved 6 (by decide),len]⟩

theorem eraseByte (p : Wiping origin x n vs i s) (space : WritableRange s x n)
    (cut : textEnd ≤ x.toNat) (lt : i < n)
    (away : x.toNat+n ≤ (stackPtr origin).toNat ∨ (stackPtr origin).toNat+8*vs.length ≤ x.toNat) :
    ∃ t, EraseWalk x n s t ∧ Wiping origin x n vs (i+1) t ∧
      Binary.Change s t (bump x i).toNat ((bump x i).toNat + 1) ∧
      PhysicalMemory.read t.external (bump x i) = some 0 := by
  have pos := p.pos
  rw [nextPc,ite_eq_right (Nat.ne_of_lt lt)] at pos
  have site : At s 0x18d7 := ⟨pos.mapped,pos.ready,pos.wide,pos.rip⟩
  have addr : gpr s 7 + (gpr s 0 <<< 0) + 0 = bump x i := by
    rw [p.address,p.atIndex lt,BitVec.shiftLeft_zero]; exact BitVec.add_zero _
  have pre : (op18d7 pos.wide).pre s := ⟨pos.rip,by
    change DataWritable s (gpr s 7 + (gpr s 0 <<< 0) + 0) 1
    rw [addr]; exact space.bytes i lt⟩
  obtain ⟨a,ha,store⟩ := site.store (op := op18d7 pos.wide) 0x18db (bump x i) (0 : BitVec 8)
    (space.bytes i lt) (by rw [space.address lt]; omega) (pinned18d7 pos.wide) pre rfl (by rw [← addr]; rfl)
  have st : PutByte s a 0x18db (bump x i) 0 :=
    ⟨store.next,store.ready,store.rip,store.regs,store.mem,store.access⟩
  have sp : stackPtr s = stackPtr origin := p.saved 4 (by decide)
  have pa := Launch.Machine.Frame.afterByte pos st space lt cut (by rw [sp]; exact away)
  obtain ⟨b,hb,eb⟩ := (ProtectedPath.start ha).edit (op := op18db pos.wide) 0x18de 0 (gpr a 0 + 1)
    (pinned18db pos.wide) ha.ip rfl rfl
  obtain ⟨d,hd,ed,fd⟩ := hb.plain (op := op18de pos.wide) 0x18e1
    (pinned18de pos.wide) hb.ip rfl rfl
  obtain ⟨t,ht,et⟩ := hd.branch (op := op18e1 pos.wide) 0x18d7 0x18e3 5
    (pinned18e1 pos.wide) hd.ip rfl rfl
  have f : cond d 5 = (!(gpr b 6 == gpr b 0)) := by
    have flags : CoreTransfer.status d = cmpSpec (gpr b 6) (gpr b 0) := sameFlags fd.flags
    rw [CoreTransfer.cond,condHolds_5,flags,cmpSpec_ZF]
  have next : gpr b 0 = BitVec.ofNat 64 (i+1) := by
    rw [eb,st.regs,p.atIndex lt]
    exact (BitVec.ofNat_add _ _).symm
  have len : (gpr b 6).toNat = n := by rw [eb,st.regs]; exact p.length
  rw [f,next,selectPc n i _ len lt] at ht
  have keep : Keep s t [0] := by
    intro r off
    have ne : r ≠ 0 := by simpa using off
    rw [et,ed,eb,st.regs]
    simp only [setReg,ne,↓reduceIte]
  have saved : Keep origin t [0,5] :=
    fun r ok => (keep r (fun bad => ok (by simp at bad; simp [bad]))).trans (p.saved r ok)
  have rsp : stackPtr t = stackPtr a := by
    change gpr t 4 = _
    rw [keep 4 (by decide)]; exact (congrFun st.regs 4).symm
  have frame : Launch.Machine.Frame t (nextPc n (i+1)) 0 vs :=
    ⟨ht.mapped,pos.wide,ht.ready,ht.ip,pa.bank.same rsp ht.mem⟩
  have cert := CertStep.ofStep site (op18d7 pos.wide) pre (pinned18d7 pos.wide)
    (by decide) (by rw [st.rip]; decide) st.next
  have target : ProtectedTarget a := by
    unfold ProtectedTarget
    rw [st.rip]
    exact ⟨by decide,by decide,fun bad => False.elim ((by decide : pcAt 0x18db ≠ pcAt 0x18cc) bad)⟩
  exact ⟨t,.cons cert (.inr ⟨i,lt,st⟩) target (.ordinary ht.safe),
    ⟨frame,saved,fun _ => by rw [et,ed,next],(keep 7 (by decide)).trans p.address,
      by rw [keep 6 (by decide)]; exact p.length⟩,
    st.change.then (.still ht.mem),by rw [ht.mem]; exact st.read⟩

theorem eraseLoop (p : Wiping origin x n vs 0 s) (space : WritableRange s x n)
    (cut : textEnd ≤ x.toNat)
    (away : x.toNat+n ≤ (stackPtr origin).toNat ∨ (stackPtr origin).toNat+8*vs.length ≤ x.toNat) :
    ∃ t, EraseWalk x n s t ∧ Wiping origin x n vs n t ∧
      Binary.Change s t x.toNat (x.toNat+n) ∧ Resident t.external x (List.replicate n 0) := by
  suffices ∀ i ≤ n, ∃ t, EraseWalk x n s t ∧ Wiping origin x n vs i t ∧
      Binary.Change s t x.toNat (x.toNat+i) ∧
      ∀ j < i, PhysicalMemory.read t.external (bump x j) = some 0 by
    obtain ⟨t,path,post,ch,zero⟩ := this n (Nat.le_refl _)
    refine ⟨t,path,post,ch,?_⟩
    intro j lt
    rw [List.getElem_replicate]
    exact zero j (by simpa using lt)
  intro i
  induction i with
  | zero =>
    exact fun _ => ⟨s,.nil _,p,.still rfl,fun _ no => False.elim (Nat.not_lt_zero _ no)⟩
  | succ i ih =>
    intro lt
    obtain ⟨a,walk,state,ch,zero⟩ := ih (by omega)
    obtain ⟨t,tail,next,last,value⟩ := eraseByte state (space.move ch) cut lt away
    have addr := space.address (show i < n from lt)
    refine ⟨t,walk.join tail,next,(ch.expand (Nat.le_refl _) (by omega)).then
      (last.expand (by omega) (by omega)),?_⟩
    intro j hj
    by_cases eq : j = i
    · subst j; exact value
    rw [last.other _ (.inl (by rw [space.address (show j < n by omega)]; omega))]
    exact zero _ (by omega)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain.Erase
