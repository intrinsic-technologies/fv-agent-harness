import Kernel.Proofs.TrapLandingBranch
import Kernel.Proofs.SysTransitionForms
import Kernel.Proofs.UserFaultFlags

noncomputable section

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform UserFault
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def stubPc (v : Int) (h : Hardware v) : Addr :=
  if v = 1 then 0x20726d else Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries (index v h)

def stubSp (v : Int) : Addr := if withError v then 0x123ffd0 else 0x123ffd8
def stubSteps (v : Int) : Nat := if withError v then 2 else 3
def vector (v : Int) : Addr := BitVec.ofNat 64 v.toNat

def pushPc (v : Int) (h : Hardware v) : Addr :=
  if withError v then stubPc v h else stubPc v h + 2

def rel (ip : Addr) : BitVec 32 := (0x207470 - (ip + 7)).extractLsb' 0 32

structure Code (v : Int) (h : Hardware v) : Prop where
  pad : withError v = false → Encoded (stubPc v h) (Form.pushImm8 0).bytes
  push : Encoded (pushPc v h) (Form.pushImm8 (BitVec.ofNat 8 v.toNat)).bytes
  jump : Encoded (pushPc v h + 2) (Form.jmp32 (rel (pushPc v h))).bytes
  dest : pushPc v h + 2 + 5 + (rel (pushPc v h)).signExtend 64 = 0x207470
  word : (BitVec.ofNat 8 v.toNat).signExtend 64 = vector v

private theorem code0 : Code 0 (by unfold Hardware; decide) :=
  ⟨by intro _; decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

private theorem code1 : Code 1 (by unfold Hardware; decide) :=
  ⟨by intro _; decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

private theorem code5 : Code 5 (by unfold Hardware; decide) :=
  ⟨by intro _; decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

private theorem code6 : Code 6 (by unfold Hardware; decide) :=
  ⟨by intro _; decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

private theorem code7 : Code 7 (by unfold Hardware; decide) :=
  ⟨by intro _; decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

private theorem code8 : Code 8 (by unfold Hardware; decide) :=
  ⟨by intro bad; exact absurd bad (by decide), by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

private theorem code10 : Code 10 (by unfold Hardware; decide) :=
  ⟨by intro bad; exact absurd bad (by decide), by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

private theorem code11 : Code 11 (by unfold Hardware; decide) :=
  ⟨by intro bad; exact absurd bad (by decide), by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

private theorem code12 : Code 12 (by unfold Hardware; decide) :=
  ⟨by intro bad; exact absurd bad (by decide), by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

private theorem code13 : Code 13 (by unfold Hardware; decide) :=
  ⟨by intro bad; exact absurd bad (by decide), by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

private theorem code14 : Code 14 (by unfold Hardware; decide) :=
  ⟨by intro bad; exact absurd bad (by decide), by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

private theorem code16 : Code 16 (by unfold Hardware; decide) :=
  ⟨by intro _; decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

private theorem code17 : Code 17 (by unfold Hardware; decide) :=
  ⟨by intro bad; exact absurd bad (by decide), by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

private theorem code18 : Code 18 (by unfold Hardware; decide) :=
  ⟨by intro _; decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

private theorem code19 : Code 19 (by unfold Hardware; decide) :=
  ⟨by intro _; decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

private theorem code21 : Code 21 (by unfold Hardware; decide) :=
  ⟨by intro bad; exact absurd bad (by decide), by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

theorem code (v : Int) (h : Hardware v) : Code v h := by
  have vs := h
  simp only [Hardware,List.mem_cons,List.not_mem_nil,or_false] at vs
  rcases vs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact code0
  · exact code1
  · exact code5
  · exact code6
  · exact code7
  · exact code8
  · exact code10
  · exact code11
  · exact code12
  · exact code13
  · exact code14
  · exact code16
  · exact code17
  · exact code18
  · exact code19
  · exact code21

theorem ip207470 : Site 0x207470 Form.cld :=
  ⟨Form.cld_ok,Form.cld_local,by decide +kernel,by intro s t; rfl⟩

theorem common {x : View} (pc : x.pc = 0x207470) (sp : x.regs[4] = 0x123ffc8)
    (user : memLoad x.ram 0x123ffe0 8 = 0x2b) : Cert 20 x (Handoff x) := by
  refine Cert.issue ip207470 pc trivial fun _ => ?_
  let y := View.mk (x.pc+1) x.regs (Runtime.setSlice x.flags 10 1 0) x.ram
  have ip : y.pc = 0x207471 := by change x.pc + 1 = _; rw [pc]; rfl
  apply (branch_dispatch (x := y) ip sp user).weaken
  intro z hz
  exact ⟨hz.pc,hz.sp,hz.arg,hz.keep,hz.ram,hz.frame,hz.ret,hz.vector⟩

theorem pushSite {ip : Addr} {n : BitVec 8} (h : Encoded ip (Form.pushImm8 n).bytes) :
    Site ip (Form.pushImm8 n) :=
  ⟨Form.pushImm8_ok n, Form.pushImm8_local n, h, by intro s t; rfl⟩

def header (x : View) (n : Addr) : View :=
  ⟨0x207470,x.put 4 0x123ffc8,x.flags,memStore x.ram 0x123ffc8 n⟩

theorem Code.issue {v : Int} {h : Hardware v} (c : Code v h) {x : View}
    (pc : x.pc = pushPc v h) (sp : x.regs[4] = 0x123ffd0) :
    Cert 2 x (fun y => y = header x (vector v)) := by
  have jump : Site (pushPc v h + 2) (Form.jmp32 (rel (pushPc v h))) :=
    ⟨Form.jmp32_ok _,Form.jmp32_local _,c.jump,by intro s t; rfl⟩
  have ptr : x.sp - 8 = 0x123ffc8 := by
    change x.regs[4] - 8 = _
    rw [sp]
    rfl
  refine Cert.issue (pushSite c.push) pc ?_ (fun _ => ?_)
  · change Inside Workspace (x.sp - 8) 8
    rw [ptr]
    slot_guard []
  refine Cert.jump jump 0x207470 c.dest (by decide) ?_ ?_
  · exact congrArg (fun a : Addr => a + 2) pc
  apply Cert.done
  simp only [Form.pushImm8,Effect.apply,Write.ram,header,c.word,ptr]
  all_goals rfl

def padded (x : View) : View :=
  ⟨x.pc+2,x.put 4 0x123ffd0,x.flags,memStore x.ram 0x123ffd0 0#64⟩

theorem pad {x : View} {ip : Addr} (ins : Encoded ip (Form.pushImm8 0).bytes)
    (pc : x.pc = ip) (sp : x.regs[4] = 0x123ffd8) :
    Cert 1 x (fun y => y = padded x) := by
  have ptr : x.sp - 8 = 0x123ffd0 := by
    change x.regs[4] - 8 = _
    rw [sp]
    rfl
  refine Cert.issue (pushSite ins) pc ?_ (fun _ => ?_)
  · change Inside Workspace (x.sp - 8) 8
    rw [ptr]
    slot_guard []
  apply Cert.done
  simp only [Form.pushImm8,Effect.apply,Write.ram,padded,ptr]
  all_goals rfl

def normalizedFrame (v : Int) (x : View) : View :=
  header (if withError v then x else padded x) (vector v)

theorem stub {v : Int} (h : Hardware v) {x : View}
    (pc : x.pc = stubPc v h) (sp : x.regs[4] = stubSp v) :
    Cert (stubSteps v) x (fun y => y = normalizedFrame v x) := by
  have c := code v h
  unfold stubSp at sp
  unfold stubSteps normalizedFrame
  cases he : withError v
  · simp only [he,Bool.false_eq_true,↓reduceIte] at sp ⊢
    apply (pad (c.pad he) pc sp).bind (m := 2)
    rintro _ rfl
    apply c.issue
    · simp only [pushPc,he,Bool.false_eq_true,↓reduceIte,padded,pc]
    · simp [padded,View.put]
  · simp only [he,↓reduceIte] at sp ⊢
    exact c.issue (by simp only [pushPc,he,↓reduceIte,pc]) sp

end Kernel.Proofs.Direct.SlotModel.TrapLanding
