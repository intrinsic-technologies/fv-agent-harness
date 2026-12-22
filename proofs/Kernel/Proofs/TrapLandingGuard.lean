import Kernel.Proofs.TrapLandingKernel

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

inductive ProtectedCert : Nat → View → (View → Prop) → Prop
  | done {x Q} : Q x → ProtectedCert 0 x Q
  | issue {n x Q pc op} : Trap.Site pc op → x.pc = pc → op.guard x →
      (∀ s, (op.book s).MXCSR = s.MXCSR) →
      (∀ sample, Frame Inputs x.ram ((op.eval x sample).apply x).ram) →
      (∀ sample, ProtectedCert n ((op.eval x sample).apply x) Q) → ProtectedCert (n+1) x Q

namespace ProtectedCert
variable {x y : View} {Q R : View → Prop} {n m : Nat}
variable {sp fl : Addr} {c d : PlatformState}

theorem bind (h : ProtectedCert n x Q) (next : ∀ y, Q y → ProtectedCert m y R) :
    ProtectedCert (n+m) x R := by
  induction h with
  | done h => rw [Nat.zero_add]; exact next _ h
  | issue site hx g mx safe _ ih =>
    rw [Nat.succ_add]
    exact .issue site hx g mx safe fun sample => ih sample next

theorem weaken (h : ProtectedCert n x Q) (f : ∀ y, Q y → R y) : ProtectedCert n x R :=
  h.bind (m := 0) fun y hy => .done (f y hy)

theorem ordinary {pc : Addr} {op : Form} (site : SlotModel.Site pc op)
    (ip : x.pc = pc) (g : op.guard x) (mx : ∀ s, (op.book s).MXCSR = s.MXCSR)
    (safe : ∀ sample, Frame Inputs x.ram ((op.eval x sample).apply x).ram)
    (next : ∀ sample, ProtectedCert n ((op.eval x sample).apply x) Q) : ProtectedCert (n+1) x Q :=
  .issue (.ofSlot site) ip g mx safe next

theorem jcc {n : Nat} {Q : View → Prop} {x : View} {pc : Addr} {c : BitVec 4} {d : BitVec 8}
    (site : SlotModel.Site pc (Form.jcc c d)) (dest fall : Addr)
    (hd : pc+2+d.signExtend 64 = dest) (hf : pc+2 = fall) (low : dest.toNat < 2^30)
    (ip : x.pc = pc)
    (cont : ProtectedCert n {x with pc := if condHolds c (StatusFlags.ofRFLAGS x.flags) then dest else fall} Q) :
    ProtectedCert (n+1) x Q := by
  refine .ordinary site ip ?_ (fun _ => rfl) (fun _ => Frame.refl _) fun _ => ?_
  · change _ → (x.pc + 2 + d.signExtend 64).toNat < 2^30
    rw [ip,hd]; exact fun _ => low
  · change ProtectedCert n {x with pc := if condHolds c (StatusFlags.ofRFLAGS x.flags) then x.pc + 2 + d.signExtend 64 else x.pc+2} Q
    rw [ip,hd,hf]; exact cont

theorem jcc32 {n : Nat} {Q : View → Prop} {x : View} {pc : Addr} {c : BitVec 4} {d : BitVec 32}
    (site : SlotModel.Site pc (Form.jcc32 c d)) (dest fall : Addr)
    (hd : pc+6+d.signExtend 64 = dest) (hf : pc+6 = fall) (low : dest.toNat < 2^30)
    (ip : x.pc = pc)
    (cont : ProtectedCert n {x with pc := if condHolds c (StatusFlags.ofRFLAGS x.flags) then dest else fall} Q) :
    ProtectedCert (n+1) x Q := by
  refine .ordinary site ip ?_ (fun _ => rfl) (fun _ => Frame.refl _) fun _ => ?_
  · change _ → (x.pc + 6 + d.signExtend 64).toNat < 2^30
    rw [ip,hd]; exact fun _ => low
  · change ProtectedCert n {x with pc := if condHolds c (StatusFlags.ofRFLAGS x.flags) then x.pc + 6 + d.signExtend 64 else x.pc+6} Q
    rw [ip,hd,hf]; exact cont

theorem ist_write (a : Nat) (m : Ram) (v : Addr) (lo : 0x121ffd0 ≤ a) (hi : a ≤ 0x121fff8) :
    Frame Inputs m (memStore m (BitVec.ofNat 64 a) v) := by
  apply away m a v (by omega)
  unfold Window Inputs Direct.Workspace InitialArg inData BootPT.area inBSS ModuleInput
  intros
  omega

macro "protected_ist " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine ProtectedCert.issue $site ?_ ?_ (fun _ => rfl) (fun _ => Frame.refl _) (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [$facts,*]; done)
   all_goals try direct_regs [Trap.Form.push,Trap.Form.pop,Trap.Form.load64,Trap.Form.test8,
     Trap.Form.cmpMem64Reg,Trap.Form.cmpMem8,Trap.Form.andMem64Imm32,shortReg,$facts,*]))

macro "protected_slot " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine ProtectedCert.ordinary $site ?_ ?_ (fun _ => rfl) (fun _ => Frame.refl _) (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [$facts,*]; done)
   all_goals try direct_regs [Form.store64,Form.cld,$facts,*]))

macro "protected_write " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine ProtectedCert.issue $site ?_ ?_ (fun _ => rfl) (fun _ => ?_) (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [$facts,*]; done)
   all_goals try direct_regs [Trap.Form.push,Trap.Form.pop,Trap.Form.load64,Trap.Form.test8,
     Trap.Form.cmpMem64Reg,Trap.Form.cmpMem8,Trap.Form.andMem64Imm32,shortReg,$facts,*]))

theorem arm (pc : x.pc = 0x2071f0) (sp : x.regs[4] = 0x121ffd8) (user : Bool)
    (cs : memLoad x.ram 0x121ffe0 8 = if user then 0x2b else 8) :
    ProtectedCert 3 x (fun y => y.pc = startArm user ∧ y.regs = x.regs ∧ y.ram = x.ram) := by
  protected_slot ip2071f0 with [pc]
  protected_ist ip2071f1 with [sp]
  · ist_guard
  refine ProtectedCert.jcc ip2071f6 0x207223 0x2071f8 (by decide) (by decide)
    (by decide) rfl ?_
  apply ProtectedCert.done
  refine ⟨?_,rfl,rfl⟩
  try direct_normalize
  rw [show memLoad x.ram 0x121ffe0#64 8 = if user then 0x2b#8 else 8#8 from cs]
  cases user <;> rfl

theorem push {ip : Addr} (site : Trap.Site ip (Trap.Form.push 0x50)) (pc : x.pc = ip)
    (sp : x.regs[4] = 0x121ffd8) : ProtectedCert 1 x (fun y => y = pushed x) := by
  protected_write site with [sp,pc]
  · ist_guard
  · exact ist_write 0x121ffd0 _ _ (by decide) (by decide)
  apply ProtectedCert.done
  simp [pushed,scratch,View.put,pc]

theorem check_ip (pc : x.pc = 0x2071f9) (rsp : x.regs[4] = 0x121ffd0)
    (ip : memLoad x.ram 0x121ffd8 64 = 0x207070) :
    ProtectedCert 3 x (fun y => y.pc = 0x20720b ∧ y.regs = x.put 0 0x207070 ∧ y.ram = x.ram) := by
  protected_slot ip2071f9 with [pc]
  protected_ist Trap.ip207200 with [rsp]
  · ist_guard
  refine ProtectedCert.jcc32 ip207205 0x2074a0 0x20720b (by decide) (by decide) (by decide) rfl ?_
  apply ProtectedCert.done
  refine ⟨?_,rfl,rfl⟩
  direct_normalize
  rw [show memLoad x.ram 0x121ffd8#64 64 = 0x207070#64 from ip]
  rfl

theorem check_cs (pc : x.pc = 0x20720b) (rsp : x.regs[4] = 0x121ffd0)
    (cs : memLoad x.ram 0x121ffe0 64 = 8) :
    ProtectedCert 2 x (fun y => y.pc = 0x207217 ∧ y.regs = x.regs ∧ y.ram = x.ram) := by
  protected_ist Trap.ip20720b with [pc,rsp]
  · ist_guard
  refine ProtectedCert.jcc32 ip207211 0x2074a0 0x207217 (by decide) (by decide) (by decide) rfl ?_
  apply ProtectedCert.done
  refine ⟨?_,rfl,rfl⟩
  direct_normalize
  rw [show memLoad x.ram 0x121ffe0#64 64 = 8#64 from cs]
  rfl

theorem adjust (pc : y.pc = 0x207217) (rsp : x.regs[4] = 0x121ffd8)
    (regs : y.regs = (pushed x).put 0 0x207070) (ram : y.ram = scratch x)
    (flags : memLoad x.ram 0x121ffe8 64 = fl) : ProtectedCert 2 y (BeforeReturn x fl) := by
  protected_write Trap.ip207217 with [pc,regs,ram,pushed,scratch]
  · ist_guard
  · exact ist_write 0x121ffe8 _ _ (by decide) (by decide)
  protected_ist ip207220 with []
  · ist_guard
  apply ProtectedCert.done
  refine ⟨rfl,?_,?_⟩
  · apply Vector.ext
    intro i hi
    by_cases a : i = 0
    · subst i
      simp
    by_cases s : i = 4
    · subst i
      simp [rsp]
    simp (disch := omega)
  · unfold adjusted maskedFlags scratch
    rw [show memLoad x.ram 0x121ffe8#64 64 = fl from flags]
    rfl

theorem kernel_body (pc : x.pc = 0x2071f8) (rsp : x.regs[4] = 0x121ffd8)
    (h : KernelFrame sp fl x.ram) : ProtectedCert 8 x (BeforeReturn x fl) := by
  apply (push ip2071f8 pc rsp).bind (m := 7)
  rintro _ rfl
  have a : (pushed x).pc = 0x2071f9 := by change x.pc + 1 = _; rw [pc]; rfl
  have b : (pushed x).regs[4] = 0x121ffd0 := by simp [pushed,View.put]
  have ip : WordAt (pushed x).ram 0x121ffd8 0x207070 :=
    h.rip.past 0x121ffd0 x.regs[0] (by decide)
  have cs : WordAt (pushed x).ram 0x121ffe0 8 :=
    h.cs.past 0x121ffd0 x.regs[0] (by decide)
  apply (check_ip a b ip.read).bind (m := 4)
  rintro y ⟨iy,ry,my⟩
  apply (check_cs iy (by rw [ry]; simp [View.put,b]) (by rw [my]; exact cs.read)).bind (m := 2)
  rintro z ⟨iz,rz,mz⟩
  exact adjust iz rsp (rz.trans ry) (mz.trans my) h.flags.read

theorem kernel (pc : x.pc = 0x2071f0) (rsp : x.regs[4] = 0x121ffd8)
    (h : KernelFrame sp fl x.ram) : ProtectedCert 11 x (BeforeReturn x fl) := by
  apply (arm pc rsp false (low h.cs)).bind (m := 8)
  rintro y ⟨iy,ry,my⟩
  apply (kernel_body (x := y) (sp := sp) (fl := fl) iy (by rw [ry,rsp])
    (by rw [my]; exact h)).weaken
  intro z hz
  refine ⟨hz.pc,hz.regs.trans ry,?_⟩
  rw [hz.ram]
  simp only [adjusted,scratch,ry,my]

theorem kernel_saved (h : UserRun.KernelSaved c d) (q : CallClean c) :
    ProtectedCert 11 (view d) (BeforeReturn (view d) c.cpu.RFLAGS) :=
  kernel h.pc h.rsp (saved_frame h q)

end ProtectedCert
end Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug
