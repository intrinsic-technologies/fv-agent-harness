import Harness.Proofs.ProcessWorkRunWriteBack
import Harness.Proofs.ProcessWorkRunChildExit

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

namespace Harness.Proofs.ProcessWorkRun.Child
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ProcessTools
open ToolsShared ToolsArgs ToolsEffects
open ToolsElf (fullCode fullFound)
open ProcessResults (Route)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s t : CPU}

private theorem saveFrame (site : Binary.Site fullCode s 0x1039)
    (mem : Loaded s.external) (room : ToolsShared.Room s)
    (top : memLoad s.external (stackPtr s) 64 = pcAt 0x21b7) (fd : gpr s 7 = 1) :
    ∃ t, ToolsTrace.LocalPath fullCode s t ∧ Offer t := by
  obtain ⟨lo,hi⟩ := (show 0x103ef0100 ≤ (stackPtr s).toNat ∧
    (stackPtr s).toNat+8 ≤ 0x103ff0000 from room)
  have space (i : Nat) (small : i ≤ 4) :
      0x103ef0000 ≤ (slotSP s i-8).toNat ∧
      (slotSP s i-8).toNat+8 ≤ (stackPtr s).toNat ∧ (stackPtr s).toNat ≤ 0x103ff0000 := by
    have atNext := room.sp (i+1) (by omega)
    rw [slotSP] at atNext
    omega
  have low (i : Nat) (small : i ≤ 4) : 8 ≤ (slotSP s i).toNat := by
    rw [room.sp i (by omega)]
    omega
  have h0 : Stacked fullCode s s 0x1039 (stackPtr s) (gpr s 5) (stackPtr s).toNat :=
    ⟨site,.nil _,mem,.refl,rfl,rfl,fun _ _ _ => rfl⟩
  obtain ⟨u1,h1,val1,d1⟩ := h0.save fullFound 0x103a 5 1
    (push_r64_effect_step_data 0x100001039 0x55 (by decide))
    (push_r64_effect_exact_data 0x100001039 0x55 (by decide)) rfl rfl rfl
    (bound := space 0 (by decide))
  obtain ⟨u2,p,e⟩ := ToolsTrace.exec h1.site.tracked 0x103d
    (mov_r64_r64_effect_step 0x10000103a 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000103a 0x48 0xe5 (by decide) (by decide))
    h1.site.rip rfl rfl rfl rfl
  have sp2 : stackPtr u2 = stackPtr u1 :=
    e.agrees.agree (.reg 4) (by change _ ∉ [Component.reg 5,.rip]; decide) rfl
  have bp2 : gpr u2 5 = stackPtr u1 := e.writes
  have h2 : Stacked fullCode s u2 0x103d (slotSP s 1) (slotSP s 1) (stackPtr s).toNat := by
    refine ⟨p.toSite,h1.path.join p.route,by rw [p.mem]; exact h1.mem,
      by rw [p.mem]; exact h1.delta,sp2.trans h1.sp,bp2.trans h1.sp,?_⟩
    intro r n4 n5
    have keep : gpr u2 r = gpr u1 r :=
      e.agrees.agree (.reg r) (by change _ ∉ [Component.reg 5,.rip]; simp; exact n5) rfl
    exact keep.trans (h1.keep r n4 n5)
  obtain ⟨u3,h3,val3,d3⟩ := h2.save fullFound 0x103f 15 2
    (push_r64_rex_effect_step_data 0x10000103d 0x41 0x57 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x10000103d 0x41 0x57 (by decide) (by decide)) rfl rfl rfl
    (bound := space 1 (by decide))
  obtain ⟨u4,h4,val4,d4⟩ := h3.save fullFound 0x1041 14 2
    (push_r64_rex_effect_step_data 0x10000103f 0x41 0x56 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x10000103f 0x41 0x56 (by decide) (by decide)) rfl rfl rfl
    (bound := space 2 (by decide))
  obtain ⟨u5,h5,val5,d5⟩ := h4.save fullFound 0x1042 3 1
    (push_r64_effect_step_data 0x100001041 0x53 (by decide))
    (push_r64_effect_exact_data 0x100001041 0x53 (by decide)) rfl rfl rfl
    (bound := space 3 (by decide))
  obtain ⟨u6,h6,_,d6⟩ := h5.save fullFound 0x1043 0 1
    (push_r64_effect_step_data 0x100001042 0x50 (by decide))
    (push_r64_effect_exact_data 0x100001042 0x50 (by decide)) rfl rfl rfl
    (bound := space 4 (by decide))
  have w1 := (StackWords.single top (by omega)).push val1 d1 (low 0 (by decide))
  have w2 : StackWords u2.external (slotSP s 1) [gpr s 5,pcAt 0x21b7] := by
    rw [p.mem]
    exact w1
  have w3 := w2.push val3 d3 (low 1 (by decide))
  have w4 := w3.push val4 d4 (low 2 (by decide))
  have w5 : StackWords u5.external (slotSP s 4)
      [gpr u4 3,gpr u3 14,gpr u2 15,gpr s 5,pcAt 0x21b7] :=
    w4.push val5 d5 (low 3 (by decide))
  have w6 := w5.keep d6 (by
    change ∀ i, SpanAt (slotSP s 5) 8 i → i < (slotSP s 4).toNat
    unfold SpanAt
    have at5 := room.sp 5 (by decide)
    have at4 := room.sp 4 (by decide)
    intros
    omega)
  obtain ⟨t,path,_,_,out,_,_,keep⟩ := Installer.Full.setupRegs h6.site
  have sp : stackPtr t = slotSP s 5 := (keep 4 (by decide)).trans h6.sp
  refine ⟨t,h6.path.join path.route,⟨⟨by rw [path.mem]; exact h6.mem,?_,?_⟩,path.toSite,
    out.trans ((h6.keep 7 (by decide) (by decide)).trans fd)⟩⟩
  · rw [sp,room.sp 5 (by decide)]
    omega
  · rw [path.mem,sp,slotSP,BitVec.sub_add_cancel]
    exact ⟨_,_,_,_,w6⟩

theorem enterWrite (site : Binary.Site body209a s 0x21b2)
    (mem : Loaded s.external) (low : 0x103ef0408 ≤ (stackPtr s).toNat)
    (high : (stackPtr s).toNat ≤ 0x103ff0000)
    (fd : gpr s 7 = 1) (nz : gpr s 2 ≠ 0) :
    ∃ t, Route s t ∧ Offer t := by
  have whereSp : (pushAddr s).toNat = (stackPtr s).toNat - 8 := by
    rw [pushAddr,sub_nat (by change 8 ≤ _; omega)]
    rfl
  obtain ⟨a,push⟩ := Wire.call21b2 site (mem.write (.inr (by omega)))
  have delta : Changed s.external a.external (SpanAt (pushAddr s) 8) := by
    rw [push.mem]
    exact change _ _ _ (by omega)
  have live := delta.live mem
  obtain ⟨b,p,regs⟩ := Installer.Full.nonempty
    ⟨push.ready,push.rip,site.wide,live.code fullFound⟩ (by rw [push.keep 2 (by decide)]; exact nz)
  have sp : stackPtr b = pushAddr s := (congrFun regs 4).trans push.sp
  obtain ⟨t,body,offer⟩ := saveFrame p.toSite (by rw [p.mem]; exact live)
    (by unfold ToolsShared.Room; rw [sp]; omega) (by rw [p.mem,sp,push.slot])
    ((congrFun regs 7).trans ((push.keep 7 (by decide)).trans fd))
  exact ⟨t,((Route.one push.trace).append p.route).append body,offer⟩

end Harness.Proofs.ProcessWorkRun.Child
