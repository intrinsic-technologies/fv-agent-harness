import Harness.Proofs.HighMainBootProtectCall
import Harness.Proofs.HighMainClockDepthOps
import Harness.Proofs.HighMainClockDepthSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain.BootTime
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Secure
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {s t a b u : X86.State σ} {i j n : Nat} {vs : List Word}
    {env : Environment σ} {value : Clock.Reading}

open Clock
open Launch.Machine (srcEnd dstEnd)

private theorem stackWriteDepth {lo hi : Nat} (ch : Binary.Change s t lo hi)
    (high : srcEnd ≤ lo) : ProtectedWrite s t :=
  ⟨Code.preserve ch (.inr (Nat.le_trans (by decide : dstEnd ≤ srcEnd) high)) (.inr high),
    LibFoot.GuestStore.above ch (Nat.le_trans (by decide : 0x100160390 ≤ srcEnd) high)⟩

variable [zone : SiteScope] {ra v : Word} [StackModel σ] [Separate σ]

omit [DataModel σ] [StackModel σ] [Separate σ] in
theorem toBufDepth (p : At s 0x165) (room : 16 ≤ (stackPtr s).toNat) :
    ∃ t, StablePath 0 s t 0x170 ∧ DepthWalk (stackPtr s).toNat s t ∧
      stackPtr t = stackPtr s - 16 ∧
      gpr t 7 = stackPtr t ∧ gpr t 5 = stackPtr s ∧ Keep s t [4,5,7] := by
  obtain ⟨a,pa,ga,ea⟩ := (StablePath.start (top := 0) p).clockEdit (op := op165 p.wide) 0x168 5 (gpr s 4)
    (pinned165 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb,eb⟩ := pa.clockEdit (op := op168 p.wide) 0x16c 4 (gpr a 4 - 16)
    (pinned168 p.wide) pa.ip rfl rfl
  obtain ⟨t,pt,gt,et⟩ := pb.clockEdit (op := op16c p.wide) 0x170 7 (gpr b 5 + (-16#64))
    (pinned16c p.wide) pb.ip rfl rfl
  have sa : stackPtr a = stackPtr s := by
    change gpr a 4 = gpr s 4
    rw [ga] <;> rfl
  have sb : stackPtr b = stackPtr s - 16 := by
    change gpr b 4 = gpr s 4 - 16
    rw [gb,ga] <;> rfl
  have within : (stackPtr b).toNat ≤ (stackPtr s).toNat := by
    rw [sb,BitVec.toNat_sub_of_le (by change 16 ≤ (stackPtr s).toNat; exact room)]
    exact Nat.sub_le _ _
  have depth : DepthWalk (stackPtr s).toNat s t :=
    .cons ea (Nat.le_refl _) (.cons eb (Nat.le_of_eq (congrArg BitVec.toNat sa)) (.one et within))
  refine ⟨t,pt,depth,?_,?_,?_,?_⟩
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
theorem toNumberDepth (p : At s 0x269) :
    ∃ t, StablePath 0 s t 0x279 ∧ DepthWalk (stackPtr s).toNat s t ∧
      stackPtr t = stackPtr s ∧
      gpr t 0 = 32 ∧ gpr t 7 = 1 ∧ gpr t 6 = gpr s 7 ∧ Keep s t [5,6,7,0] := by
  obtain ⟨a,pa,ga,ea⟩ := (StablePath.start (top := 0) p).clockEdit (op := op269 p.wide) 0x26c 5 (gpr s 4)
    (pinned269 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb,eb⟩ := pa.clockEdit (op := op26c p.wide) 0x26f 6 (gpr a 7)
    (pinned26c p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc,ec⟩ := pb.clockEdit (op := op26f p.wide) 0x274 7 1
    (pinned26f p.wide) pb.ip rfl rfl
  obtain ⟨t,pt,gt,et⟩ := pc.clockEdit (op := op274 p.wide) 0x279 0 32
    (pinned274 p.wide) pc.ip rfl rfl
  have sa : stackPtr a = stackPtr s := by
    change gpr a 4 = gpr s 4
    rw [ga] <;> rfl
  have sb : stackPtr b = stackPtr s := by
    change gpr b 4 = gpr s 4
    rw [gb,ga] <;> rfl
  have sc : stackPtr c = stackPtr s := by
    change gpr c 4 = gpr s 4
    rw [gc,gb,ga] <;> rfl
  have depth : DepthWalk (stackPtr s).toNat s t :=
    .cons ea (Nat.le_refl _) (.cons eb (Nat.le_of_eq (congrArg BitVec.toNat sa))
      (.cons ec (Nat.le_of_eq (congrArg BitVec.toNat sb))
        (.one et (Nat.le_of_eq (congrArg BitVec.toNat sc)))))
  refine ⟨t,pt,depth,?_,by rw [gt]; rfl,by rw [gt,gc]; rfl,by rw [gt,gc,gb,ga]; rfl,?_⟩
  · change gpr t 4 = _
    rw [gt,gc,gb,ga]; rfl
  · intro j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [gt,gc,gb,ga]
    simp only [setReg,free.1,free.2.1,free.2.2.1,free.2.2.2,ite_false]

theorem toRequestDepth (p : Fr s 0x164 5 [ra])
    (room : srcEnd + 40 ≤ (stackPtr s).toNat) :
    ∃ t, ProtectedWalk s t ∧ StableWalk (stackPtr s).toNat s t ∧
      DepthWalk (stackPtr s).toNat s t ∧ Request s t ra := by
  have h : At s 0x164 := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨a,ea⟩ := (h.site (pinned164 p.wide)).pushReg p.bank.room 0x165 5 1
    (op164 p.wide).step (op164 p.wide).writes rfl rfl rfl
  obtain ⟨qa,da,ca⟩ := pushedFrame p ea
  have bufferRoom : 16 ≤ (stackPtr a).toNat := by
    have low : 0x100300000 + 8 ≤ (stackPtr a).toNat := qa.bank.free.1
    omega
  obtain ⟨b,pb,db,sb,ptr,bp,kb⟩ := toBufDepth ⟨qa.mapped,qa.ready,qa.wide,qa.rip⟩ bufferRoom
  obtain ⟨x,y,bank⟩ := reserve16 (n := 2) qa.bank sb pb.mem
  have qb : Fr b 0x170 2 [x,y,gpr s 5,ra] := ⟨pb.mapped,p.wide,pb.ready,pb.ip,bank⟩
  obtain ⟨c,ec⟩ := pb.toAt.call qb.bank.room 0x268 0x175 0xf3
    (pinned170 p.wide) rfl rfl (by decide)
  obtain ⟨qc,dc,cc⟩ := pushedFrame qb ec
  have hc : At c 0x268 := ⟨qc.mapped,qc.ready,qc.wide,qc.rip⟩
  obtain ⟨d,ed⟩ := (hc.site (pinned268 p.wide)).pushReg qc.bank.room 0x269 5 1
    (op268 p.wide).step (op268 p.wide).writes rfl rfl rfl
  obtain ⟨qd,dd,cd⟩ := pushedFrame qc ed
  obtain ⟨t,pt,dt,st,nr,clk,ts,kt⟩ := toNumberDepth ⟨qd.mapped,qd.ready,qd.wide,qd.rip⟩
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
  have e₁ := CertStep.ofStep h (op164 p.wide) ⟨h.ip,p.bank.room⟩ (pinned164 p.wide)
    (by decide) (by rw [ea.rip]; decide) ea.step
  have e₂ := CertStep.ofStep pb.toAt (op170 p.wide) ⟨pb.ip,qb.bank.room⟩ (pinned170 p.wide)
    (by decide) (by rw [ec.rip]; decide) ec.step
  have e₃ := CertStep.ofStep hc (op268 p.wide) ⟨hc.ip,qc.bank.room⟩ (pinned268 p.wide)
    (by decide) (by rw [ed.rip]; decide) ed.step
  have path := ProtectedWalk.cons e₁ (stackWriteDepth ca (by omega)) (target ea.rip)
    (pb.safe.join (.cons e₂ (stackWriteDepth cc (by omega)) (target ec.rip)
      (.cons e₃ (stackWriteDepth cd (by omega)) (target ed.rip) pt.safe)))
  have saved : StableWalk (stackPtr s).toNat s a := StableWalk.change e₁.next ca (Nat.le_refl _)
  have called : StableWalk (stackPtr s).toNat b c := StableWalk.change e₂.next cc (by omega)
  have pushed : StableWalk (stackPtr s).toNat c d := StableWalk.change e₃.next cd (by omega)
  have stable := (saved.join (pb.stable.mono (Nat.zero_le _))).join
    ((called.join pushed).join (pt.stable.mono (Nat.zero_le _)))
  have depthWalk : DepthWalk (stackPtr s).toNat s t :=
    .cons e₁.next (Nat.le_refl _) ((db.mono (larger := (stackPtr s).toNat) (by omega)).join
      (.cons e₂.next (by omega) (.cons e₃.next (by omega) (dt.mono (by omega)))))
  refine ⟨t,path,stable,depthWalk,path.walk.forget,pt.toAt,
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

theorem enterTypedDepth (p : Fr s i (n+6) vs) (call : Pushed s t 0x164 (pcAt j))
    (bound : srcEnd + 48 ≤ (stackPtr s).toNat) : TypedEntryDepth s t j := by
  obtain ⟨pt,descent,ch⟩ := Clock.pushedFrame p call
  have frame : Fr t 0x164 5 [pcAt j] :=
    ⟨pt.mapped,pt.wide,pt.ready,pt.rip,pt.bank.free.fewer (by omega),
      pt.bank.used.1,pt.bank.used.2.1,trivial⟩
  have depth : (stackPtr t).toNat + 8 = (stackPtr s).toNat := descent.rsp
  obtain ⟨a,w,stable,below,q⟩ := toRequestDepth frame (by omega)
  obtain ⟨x,y,bank⟩ := q.bank
  have high := bank.free.low
  have len := q.size
  exact ⟨a,⟨call,q,descent.path.join q.path,depth,by omega,ch,
    (ch.expand (by omega) (Nat.le_refl _)).then (q.delta.expand (by omega) (by omega))⟩,
    w,stable.mono (by omega),below.mono (by omega)⟩

theorem callTypedDepth (p : Fr s i (n+6) vs) (call : Pushed s t 0x164 (pcAt j))
    (cert : CertStep s t) (bound : srcEnd + 48 ≤ (stackPtr s).toNat) : TypedCallDepth s t j := by
  obtain ⟨a,clock,w,stable,below⟩ := enterTypedDepth p call bound
  have path := ProtectedWalk.cons cert (stackWriteDepth clock.spill (by omega)) (target call.rip) w
  exact ⟨a,⟨clock,path.walk⟩,path,
    (StableWalk.change cert.next clock.spill (Nat.le_refl _)).join stable,
    .cons cert.next (Nat.le_refl _) below⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain.BootTime
