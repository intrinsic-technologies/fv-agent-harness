import Kernel.Proofs.NicExecAttributeSites
import Kernel.Proofs.NicExecQueueBranch
import Kernel.Proofs.DwordCompareMtu

namespace Kernel.Proofs.Direct.NicExec.Attributes
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y : View}

def width (m : Ram) := memLoad m 0x123feb0 32

def mtu (m : Ram) := memLoad m 0x123fec0 32

def next (x : View) : Addr :=
  if x.regs[0].setWidth 32 = 0 then 0x208ed0
  else if (mtu x.ram).toNat < 1500 then 0x208ed0
  else if (width x.ram).toNat < 32 then 0x208ed0
  else if 48 < (width x.ram).toNat then 0x208ed0 else 0x208eb6

structure Checked (x y : View) : Prop where
  pc : y.pc = next x
  regs : KeepsRegs [0] x.regs y.regs
  ram : y.ram = x.ram

theorem floor (ip : x.pc = 0x208ea6) (bp : x.regs[5] = 0x123ffd0) :
    GuardCert 3 x (fun y =>
      y.pc = (if (width x.ram).toNat < 32 then 0x208ed0 else 0x208eb1) ∧
      y.regs = x.put 0 ((width x.ram).setWidth 64) ∧ y.ram = x.ram) := by
  apply GuardCert.atPc ip
  guard_step ip208ea6 with [bp]
  · direct_guard []
  change GuardCert 2 ⟨0x208eac,x.put 0 ((width x.ram).setWidth 64),x.flags,x.ram⟩ _
  refine .issue ip208eac rfl trivial (fun _ => .nil) fun _ => ?_
  change GuardCert 1 ⟨0x208eaf,x.put 0 ((width x.ram).setWidth 64),
    (cmpSpec ((x.put 0 ((width x.ram).setWidth 64))[0].setWidth 32) 32).store x.flags,x.ram⟩ _
  refine GuardCert.jcc ip208eaf 0x208ed0 0x208eb1 (by decide) rfl (by decide) rfl
    (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,PrepParams.cmp_jb,decide_eq_true_eq]
  simp [View.put]

theorem ceiling (ip : x.pc = 0x208eb1) :
    GuardCert 2 x (NicAdmin.Probe.Branch
      (if 48 < (x.regs[0].setWidth 32).toNat then 0x208ed0 else 0x208eb6) x) := by
  apply GuardCert.atPc ip
  refine .issue ip208eb1 rfl trivial (fun _ => .nil) fun _ => ?_
  change GuardCert 1 ⟨0x208eb4,x.regs,(cmpSpec (x.regs[0].setWidth 32) 48).store x.flags,x.ram⟩ _
  refine GuardCert.jcc ip208eb4 0x208ed0 0x208eb6 (by decide) rfl (by decide) rfl
    (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,PrepParams.cmp_ja,decide_eq_true_eq]
  rfl

theorem keepWidth (x : View) : KeepsRegs [0] x.regs (x.put 0 ((width x.ram).setWidth 64)) := by
  intro j hj free
  simp at free
  simp [View.put,Ne.symm free]

theorem validate (ip : x.pc = 0x208e96) (bp : x.regs[5] = 0x123ffd0) :
    ∃ n, n ≤ 9 ∧ GuardCert n x (Checked x) := by
  have start := Queue.attributeResult ip
  by_cases failed : x.regs[0].setWidth 32 = 0
  · refine ⟨2,by decide,start.weaken ?_⟩
    intro y out
    refine ⟨?_,by rw [out.regs]; exact KeepsRegs.refl _ _,out.ram⟩
    simpa only [Queue.resultPC,next,ite_eq_left failed] using out.pc
  have first : GuardCert 2 x (NicAdmin.Probe.Branch 0x208e9a x) := by
    simpa only [Queue.resultPC,ite_eq_right failed] using start
  have second : GuardCert 4 x (NicAdmin.Probe.Branch
      (if (mtu x.ram).toNat < 1500 then 0x208ed0 else 0x208ea6) x) := by
    refine first.bind (m := 2) ?_
    intro y out
    apply GuardCert.atPc out.pc
    rw [out.regs,out.ram]
    apply (DwordCompare.nicMtu x.regs y.flags x.ram bp).weaken
    rintro _ rfl
    exact ⟨rfl,rfl,rfl⟩
  by_cases small : (mtu x.ram).toNat < 1500
  · refine ⟨4,by decide,second.weaken ?_⟩
    intro y out
    refine ⟨?_,by rw [out.regs]; exact KeepsRegs.refl _ _,out.ram⟩
    simpa only [next,ite_eq_right failed,ite_eq_left small] using out.pc
  have third : GuardCert 7 x (fun y =>
      y.pc = (if (width x.ram).toNat < 32 then 0x208ed0 else 0x208eb1) ∧
      y.regs = x.put 0 ((width x.ram).setWidth 64) ∧ y.ram = x.ram) := by
    refine second.bind (m := 3) ?_
    intro y out
    have here : y.pc = 0x208ea6 := by simpa only [ite_eq_right small] using out.pc
    apply GuardCert.atPc here
    rw [out.regs,out.ram]
    exact floor rfl bp
  by_cases low : (width x.ram).toNat < 32
  · refine ⟨7,by decide,third.weaken ?_⟩
    rintro y ⟨pc,r,m⟩
    refine ⟨?_,by rw [r]; exact keepWidth x,m⟩
    simpa only [next,ite_eq_right failed,ite_eq_right small,ite_eq_left low] using pc
  refine ⟨9,by decide,third.bind (m := 2) ?_⟩
  rintro y ⟨pc,r,m⟩
  rw [ite_eq_right low] at pc
  apply (ceiling pc).weaken
  intro z out
  refine ⟨?_,by rw [out.regs,r]; exact keepWidth x,out.ram.trans m⟩
  rw [out.pc,r]
  rw [next,ite_eq_right failed,ite_eq_right small,ite_eq_right low]
  simp [View.put]

structure CompareCall (x y : View) : Prop where
  pc : y.pc = 0x206f10
  sp : y.regs[4] = 0x123fe88
  bp : y.regs[5] = 0x123ffd0
  src : y.regs[7] = 0x123feb8
  mac : y.regs[6] = 0x62a9c6
  len : y.regs[2] = 6
  keep : KeepsRegs [2,4,6,7] x.regs y.regs
  mem : y.ram = memStore x.ram 0x123fe88 0x208ecc#64

theorem compareCall (ip : x.pc = 0x208eb6) (sp : x.regs[4] = 0x123fe90)
    (bp : x.regs[5] = 0x123ffd0) : GuardCert 4 x (CompareCall x) := by
  apply GuardCert.atPc ip
  guard_flow_208eb6 [sp,bp]
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [sp]
  · simp [bp]
  · simp
  · simp
  · simp
  · intro j hj free
    simp at free
    obtain ⟨a,b,c,d⟩ := free
    simp [Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d]
  · simp [sp]

end Kernel.Proofs.Direct.NicExec.Attributes
