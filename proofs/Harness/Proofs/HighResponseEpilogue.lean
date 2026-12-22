import Harness.Proofs.HighResponseFrame
import Harness.Proofs.ProcessService.HighHistoryFrame

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open Transport

section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ}

theorem x3fa9 (h : CertCursor bindingCode origin s 0x3fa9) :
    ∃ t, CertCursor bindingCode origin t 0x3fac ∧
      gpr t = setReg (gpr s) 0 ((dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3fac
    (mov_r32_r32_rex_effect_step 0x100003fa9 0x44 0xf8 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100003fa9 0x44 0xf8 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

theorem x3fac (h : CertCursor bindingCode origin s 0x3fac) :
    ∃ t, CertCursor bindingCode origin t 0x3fb3 ∧
      gpr t = setReg (gpr s) 4 (gpr s 4 + 0x1b8) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3fb3
    (add_r64_imm32_effect_step 0x100003fac 0x48 0xc4 0x1b8 (by decide) (by decide) (by decide))
    (add_r64_imm32_effect_exact 0x100003fac 0x48 0xc4 0x1b8 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 4) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl

open ToolsArgs (ReturnLayout SavedLayout slotSP savedIndex)
variable {after : σ} {verdict : Word} [DataModel σ]

theorem bindingRestore [StackModel σ] (layout : ReturnLayout s after)
    (p6 : Exiting bindingCode s t 0x3fb3 6 after verdict)
    (safe : SafeReturn (stackTop s)) : ∃ u, Back s u after verdict ∧ CertWalk s u := by
  obtain ⟨t5,p5⟩ := Exiting.popSlot layout p6 (by decide) 0x3fb4 1
    (pop_r64_effect_step_data 0x100003fb3 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100003fb3 0x5b (by decide)) rfl rfl rfl
  obtain ⟨t4,p4⟩ := Exiting.popSlot layout p5 (by decide) 0x3fb6 2
    (pop_r64_rex_effect_step_data 0x100003fb4 0x41 0x5c (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100003fb4 0x41 0x5c (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t3,p3⟩ := Exiting.popSlot layout p4 (by decide) 0x3fb8 2
    (pop_r64_rex_effect_step_data 0x100003fb6 0x41 0x5d (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100003fb6 0x41 0x5d (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t2,p2⟩ := Exiting.popSlot layout p3 (by decide) 0x3fba 2
    (pop_r64_rex_effect_step_data 0x100003fb8 0x41 0x5e (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100003fb8 0x41 0x5e (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t1,p1⟩ := Exiting.popSlot layout p2 (by decide) 0x3fbc 2
    (pop_r64_rex_effect_step_data 0x100003fba 0x41 0x5f (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100003fba 0x41 0x5f (by decide) (by decide)) rfl rfl rfl
  obtain ⟨t0,p0⟩ := Exiting.popSlot layout p1 (by decide) 0x3fbd 1
    (pop_r64_effect_step_data 0x100003fbc 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100003fbc 0x5d (by decide)) rfl rfl rfl
  exact Exiting.leave layout p0 rfl rfl safe

end

theorem highEpilogue : HighEpilogue := by
  intro σ _ _ _ _ _ _ _ _ s t bs p size out safe walk
  obtain ⟨a,ha,ga⟩ := x3fa9 (CertCursor.start (p.site bindingFound))
  obtain ⟨b,hb,gb⟩ := x3fac ha
  have bound := p.size
  have := p.args.depth
  have layout := restore p.args.room p.args.loaded p.args.target p.delta (by
    unfold ReplyLocal; intros; omega)
  have exit : Exiting bindingCode s b 0x3fb3 6 t.external (BitVec.ofNat 64 bs.length) := by
    refine ⟨⟨hb.toSite,p.path.join hb.toCursor.path,hb.mem,?_,by intros; omega,?_⟩,walk.join hb.cert⟩
    · change gpr b 4 = _
      rw [gb,ga]
      change stackPtr t + 0x1b8 = _
      rw [p.sp,bottom,BitVec.sub_add_cancel]
    · rw [gb,ga,size]; exact u32_widen (by omega)
  obtain ⟨u,h,cert⟩ := bindingRestore layout exit safe
  have d : Changed s.external u.external (ReplyWrites s bs.length) := h.mem.symm ▸ p.total
  refine ⟨u,⟨?_,d,h.mem.symm ▸ out,p.size,?_,?_⟩,h.mem,cert⟩
  · rw [h.mem]; exact h
  · intro x hx
    exact d.keep x (by unfold ReplyWrites Spills; unfold PrivateByte at hx; omega)
  · rw [h.mem]; exact p.sentinel

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
