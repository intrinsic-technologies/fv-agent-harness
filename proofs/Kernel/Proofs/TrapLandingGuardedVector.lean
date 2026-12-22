import Kernel.Proofs.TrapLandingGuardedSave

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding.Protection
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform UserFault
open Direct.LoaderBoundary (AvoidCert Avoids)
open Debug.Logged (standard)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {x : View} {v : Int}

theorem push {ip : Addr} {imm : BitVec 8} {a : Addr}
    (ins : Encoded ip (Form.pushImm8 imm).bytes)
    (pc : x.pc = ip) (ptr : x.sp - 8 = a)
    (area : Inside Workspace a 8)
    (log : ∀ u : Addr, Avoids SlotModel.LoaderBoundary.Protected (Write.store a u).journal) :
    Block 1 x (fun y => y =
      ⟨x.pc+2,x.put 4 a,x.flags,memStore x.ram a (imm.signExtend 64)⟩) := by
  refine AvoidCert.issue (standard (pushSite ins) (fun _ => rfl)) pc ?_ ?_ fun _ => ?_
  · change Inside Workspace (x.sp - 8) 8
    rw [ptr]
    exact area
  · intro _
    change Avoids _ (Write.store (x.sp-8) (imm.signExtend 64)).journal
    rw [ptr]
    exact log _
  apply AvoidCert.done
  simp only [Form.pushImm8,Effect.apply,Write.ram,ptr]
  all_goals rfl

theorem number {h : Hardware v} (c : Code v h)
    (pc : x.pc = pushPc v h) (sp : x.regs[4] = 0x123ffd0) :
    Block 2 x (fun y => y = header x (vector v)) := by
  have jumpSite : SlotModel.Site (pushPc v h + 2) (Form.jmp32 (rel (pushPc v h))) :=
    ⟨Form.jmp32_ok _,Form.jmp32_local _,c.jump,by intro s t; rfl⟩
  have ptr : x.sp - 8 = 0x123ffc8 := by
    change x.regs[4] - 8 = _
    rw [sp]
    rfl
  apply (push c.push pc ptr (by slot_guard []) (fun _ =>
    SlotModel.LoaderBoundary.protectedStore (by decide) (by decide) (by decide) (by decide))).bind (k := 1)
  rintro _ rfl
  refine AvoidCert.jump (standard jumpSite (fun _ => rfl)) 0x207470 c.dest (by decide)
    (congrArg (fun a : Addr => a + 2) pc) (.done ?_)
  rw [c.word]
  all_goals rfl

theorem pad {ip : Addr} (ins : Encoded ip (Form.pushImm8 0).bytes)
    (pc : x.pc = ip) (sp : x.regs[4] = 0x123ffd8) :
    Block 1 x (fun y => y = padded x) := by
  have ptr : x.sp - 8 = 0x123ffd0 := by
    change x.regs[4] - 8 = _
    rw [sp]
    rfl
  have result := push (imm := 0#8) ins pc ptr (by slot_guard []) (fun _ =>
    SlotModel.LoaderBoundary.protectedStore (by decide) (by decide) (by decide) (by decide))
  rw [show (0#8).signExtend 64 = 0#64 from rfl] at result
  exact result

theorem stub (h : Hardware v) (pc : x.pc = stubPc v h) (sp : x.regs[4] = stubSp v) :
    Block (stubSteps v) x (fun y => y = normalizedFrame v x) := by
  have c := code v h
  unfold stubSp at sp
  unfold stubSteps normalizedFrame
  cases he : withError v
  · simp only [he,Bool.false_eq_true,↓reduceIte] at sp ⊢
    apply (pad (c.pad he) pc sp).bind (k := 2)
    rintro _ rfl
    apply number c
    · simp only [pushPc,he,Bool.false_eq_true,↓reduceIte,padded,pc]
    · simp [padded,View.put]
  · simp only [he,↓reduceIte] at sp ⊢
    exact number c (by simp only [pushPc,he,↓reduceIte,pc]) sp

theorem dispatch (h : Hardware v) (pc : x.pc = stubPc v h) (sp : x.regs[4] = stubSp v)
    (user : memLoad x.ram 0x123ffe0 8 = 0x2b) :
    Block (stubSteps v + 20) x (Arrived v x) := by
  apply (stub h pc sp).bind (k := 20)
  rintro _ rfl
  exact (common (x := normalizedFrame v x) rfl (by simp [normalizedFrame,header,View.put])
    ((selector_past v x).trans user)).weaken fun _ hh => hh.handler.arrived

end Kernel.Proofs.Direct.SlotModel.TrapLanding.Protection
