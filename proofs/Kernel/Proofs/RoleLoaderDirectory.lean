import Kernel.Proofs.RoleLoaderLateSites
import Kernel.Proofs.FsRecoveryForkWrites
import Kernel.Proofs.UserAllocRunCount
import Kernel.Proofs.RoleLoaderHandoff

namespace Kernel.Proofs.Direct.RoleLoader
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open FsRecovery.Fork (incMem32 incMem32_ok incMem32_local)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def decMem32 (am : AddrMode) : Form where
  bytes := 0xff :: am.modrm 1 :: am.tail
  book := record (2+am.tail.length) (.rmw 0) (fun _ => false)
  guard x := Inside Workspace (x.ea am (2+am.tail.length)) 4
  eval x _ :=
    let k := 2+am.tail.length
    let a := x.ea am k
    let out := decSpec (StatusFlags.ofRFLAGS x.flags) (memLoad x.ram a 32)
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,out.2.store x.flags,.store a out.1⟩

theorem decMem32_ok (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) : Verified (decMem32 am) := by
  intro inst _ _ s h _ hc g
  let k := 2+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : Inside Workspace (am.addrAt s k) 4 := ea.symm ▸
    (show Inside Workspace ((project s).ea am k) 4 from g)
  have len : (decMem32 am).bytes.length = k := by simp [decMem32,k]; omega
  have step := IRQ.Library.X86Proofs.dec_m_step s a [] (by simp) (by decide) 32 (.inr rfl)
    rfl rfl rfl rfl am hv (AddrContext.legacy s.DS am hx hb).toSeg
    (encodedAt h hc) (by have low := hc.low; rw [len] at low; exact low)
    (h.writable guard) (h.writable guard).mem
  let addr := am.addrAt s k
  let out := fun t : BusCpu => decSpec (StatusFlags.ofRFLAGS t.RFLAGS)
    ((Operand.mem addr : Operand 32).read t)
  have rd := BusMemory.load_ram s.external (am.addrAt s k) 32 guard.1
  refine ⟨g,_,step,rfl,fixedPart_afterStep_rmw s k addr out 0 _,advancePC a.ready _,rfl,?_,?_,.rmw⟩
  · change (decSpec (StatusFlags.ofRFLAGS s.RFLAGS)
      (memLoad s.external (am.addrAt s k) 32)).2.store s.RFLAGS = _
    rw [rd,ea]; rfl
  · refine Eq.trans (afterStep_rmw_external s k addr out 0 _) ?_
    apply Eq.trans (bus_write _ _ _)
    change (Write.store (am.addrAt s k) (decSpec (StatusFlags.ofRFLAGS s.RFLAGS)
      (memLoad s.external (am.addrAt s k) 32)).1).bus s.external = _
    rw [rd,ea]; rfl

theorem decMem32_local (am) : Local (decMem32 am) := by
  apply Form.local_of_mem
  intro x m h g
  have guard : Inside Workspace (x.ea am (2+am.tail.length)) 4 := g
  have rd := h.load (a := x.ea am (2+am.tail.length)) (n := 32) (guard.mono fun _ => .inl)
  refine ⟨g,fun _ => ?_⟩
  simp only [decMem32]
  erw [rd]; rfl

theorem ip2080a4 : Site 0x2080a4 (decMem32 (.rip 0x1aa56)) :=
  ⟨decMem32_ok _ (by unfold AddrMode.Valid; decide) rfl rfl,decMem32_local _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip2080b7 : Site 0x2080b7 (incMem32 (.base 1 (.d32 0x222b00))) :=
  ⟨incMem32_ok _ (by unfold AddrMode.Valid; decide) rfl rfl,incMem32_local _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip200e6f : Site 0x200e6f (incMem32 (.rip 0x21c8b)) :=
  ⟨incMem32_ok _ (by unfold AddrMode.Valid; decide) rfl rfl,incMem32_local _,
    by decide +kernel,by intro s t; rfl⟩

def rootRef (m : Ram) := memStore m 0x222b00#64 (memLoad m 0x222b00#64 32 + 1)
def setDirectory (m : Ram) :=
  let r := memStore m 0x222b00#64 (memLoad m 0x222b00#64 32 - 1)
  let w := memStore r 0x228c38#64 (memLoad m 0x228c38#64 32 + 1)
  memStore w 0x20d874#64 3#32

def DirectoryKeep (p : Addr) :=
  ¬ Window 0x222b00 4 p ∧ ¬ Window 0x228c38 4 p ∧ ¬ Window 0x20d874 4 p

structure Directory (x y : View) : Prop where
  pc : y.pc = 0x2080c3
  sp : y.regs[4] = x.regs[4]
  bp : y.regs[5] = x.regs[5]
  ram : y.ram = setDirectory x.ram

variable {x y z : View} {i : Fin 16}

theorem ref_inc {pc next a : Addr} {am : AddrMode}
    (site : Site pc (incMem32 am)) (ip : x.pc = pc)
    (ea : x.ea am (2+am.tail.length) = a)
    (endPc : pc + bump (2+am.tail.length) = next) (safe : Inside Workspace a 4) :
    Cert 1 x (fun y => y.pc = next ∧ y.regs = x.regs ∧
      y.ram = memStore x.ram a (memLoad x.ram a 32 + 1)) := by
  refine Cert.issue site ip ?_ (fun _ => .done ⟨?_,rfl,?_⟩)
  · change Inside Workspace (x.ea am (2+am.tail.length)) 4
    rw [ea]; exact safe
  · change x.pc + bump (2+am.tail.length) = next
    rw [ip,endPc]
  · simp only [incMem32,Effect.apply,Write.ram,Form.inc_value,ea]

theorem ref_dec {pc next a : Addr} {am : AddrMode}
    (site : Site pc (decMem32 am)) (ip : x.pc = pc)
    (ea : x.ea am (2+am.tail.length) = a)
    (endPc : pc + bump (2+am.tail.length) = next) (safe : Inside Workspace a 4) :
    Cert 1 x (fun y => y.pc = next ∧ y.regs = x.regs ∧
      y.ram = memStore x.ram a (memLoad x.ram a 32 - 1)) := by
  refine Cert.issue site ip ?_ (fun _ => .done ⟨?_,rfl,?_⟩)
  · change Inside Workspace (x.ea am (2+am.tail.length)) 4
    rw [ea]; exact safe
  · change x.pc + bump (2+am.tail.length) = next
    rw [ip,endPc]
  · simp only [decMem32,Effect.apply,Write.ram,ea,decSpec]

theorem root_ref (pc : x.pc = 0x200e6f) :
    Cert 1 x (fun y => y.pc = 0x200e75 ∧ y.regs = x.regs ∧ y.ram = rootRef x.ram) := by
  exact ref_inc (a := 0x222b00#64) ip200e6f pc
    (by simp only [View.ea,pc]; decide) (by decide) (by direct_bounds)

theorem work_index (pc : x.pc = 0x2080aa) (work : memLoad x.ram 0x4292f0#64 32 = 3#32) :
    Cert 2 x (fun y => y.pc = 0x2080b7 ∧ y.regs[0] = 3#64 ∧ y.regs[1] = 0x6138#64 ∧
      y.regs[4] = x.regs[4] ∧ y.regs[5] = x.regs[5] ∧ y.ram = x.ram) := by
  have load : x.pc + 6#64 + (0x221240#32).signExtend 64 = 0x4292f0#64 := by
    rw [pc]; decide
  have next : x.pc + 6#64 = 0x2080b0#64 := by rw [pc]; decide
  refine Cert.issue ip2080aa pc ?_ fun _ => ?_
  · change Inside Inputs (x.pc + 6#64 + (0x221240#32).signExtend 64) 4
    rw [load]
    direct_bounds
  change Cert 1 ⟨x.pc+6#64,x.put 0
    ((memLoad x.ram (x.pc+6#64+(0x221240#32).signExtend 64) 32).setWidth 64),x.flags,x.ram⟩ _
  rw [load,next,work]
  extra_step ip2080b0 with [Form.mul_value]
  apply Cert.done
  exact ⟨rfl,by simp,by simp,by simp,by simp,rfl⟩

theorem set_cwd (pc : x.pc = 0x2080bd) (ino : x.regs[0] = 3#64) :
    Cert 1 x (fun y => y.pc = 0x2080c3 ∧ y.regs = x.regs ∧
      y.ram = memStore x.ram 0x20d874#64 3#32) := by
  apply Cert.atPc pc
  loader_cwd [ino]
  rw [ino]
  exact .done ⟨rfl,rfl,rfl⟩

theorem directory (pc : x.pc = 0x2080a4) (work : memLoad x.ram 0x4292f0 32 = 3) :
    Cert 5 x (Directory x) := by
  have sub := ref_dec (a := 0x222b00#64) (next := 0x2080aa) ip2080a4 pc
    (by simp only [View.ea,pc]; decide) (by decide) (by direct_bounds)
  refine sub.bind (m := 4) fun u first => ?_
  have ino : memLoad u.ram 0x4292f0#64 32 = 3#32 := by
    rw [first.2.2,read_past _ _ _ _ _ (by decide)]
    exact work
  refine (work_index first.1 ino).bind (m := 2) fun v h => ?_
  obtain ⟨ip,ax,cx,sp,bp,ram⟩ := h
  have addr : v.ea (.base 1 (.d32 0x222b00)) 6 = 0x228c38#64 := by
    change v.regs[1] + 0x222b00#64 = _
    rw [cx]; decide
  refine (ref_inc (next := 0x2080bd) ip2080b7 ip addr (by decide) (by direct_bounds)).bind
    (m := 1) fun t inc => ?_
  apply (set_cwd inc.1 (by rw [inc.2.1,ax])).weaken
  rintro z ⟨endPc,regs,mem⟩
  refine ⟨endPc,by rw [regs,inc.2.1,sp,first.2.1],by rw [regs,inc.2.1,bp,first.2.1],?_⟩
  rw [mem,inc.2.2,ram,first.2.2,read_past _ _ _ _ _ (by decide)]
  rfl

theorem Directory.frame (h : Directory x y) : Frame DirectoryKeep x.ram y.ram := by
  rw [h.ram]
  exact Frame.afterWrite _ _ _
    (Frame.afterWrite _ _ _
      (Frame.afterWrite _ _ _ (Frame.refl _) (by decide) (fun _ hp l u => hp.1 ⟨l,u⟩))
      (by decide) (fun _ hp l u => hp.2.1 ⟨l,u⟩))
    (by decide) (fun _ hp l u => hp.2.2 ⟨l,u⟩)

theorem Directory.files (h : Directory x y) (loading : Registry.Loading 3 x.ram) :
    Registry.BootFiles 0 y.ram := by
  apply loading.boot_files.frame
  refine h.frame.mono ?_
  intro p hp
  have := tables_below hp
  unfold DirectoryKeep Window
  rcases hp with ⟨j,w⟩ | ⟨j,w⟩ | range
  · unfold Window at w
    omega
  · unfold Window at w
    omega
  · omega

theorem Directory.pages (h : Directory x y) : Frame (SlotInit.pages i) x.ram y.ram := by
  refine h.frame.mono ?_
  intro p hp
  have := (BootPT.slot_bounds i).1
  unfold SlotInit.pages Window at hp
  unfold DirectoryKeep Window
  omega

theorem Directory.layout (h : Directory x y) (old : UserMap.LayoutWords x.ram) :
    UserMap.LayoutWords y.ram := by
  refine old.frame (h.frame.mono ?_)
  intro p hp
  unfold UserMap.layoutArea Window at hp
  unfold DirectoryKeep Window
  omega

theorem Directory.context (h : Directory x y) {entry sp : Addr} (old : Context x.ram i entry sp) :
    Context y.ram i entry sp := by
  refine old.frame (h.frame.mono ?_)
  intro p hp
  have := proc_nat i
  unfold ContextRegion SavedRegion Window at hp
  unfold DirectoryKeep Window
  omega

theorem Directory.brk (h : Directory x y) (old : UserAlloc.BrkBounds x.ram i) :
    UserAlloc.BrkBounds y.ram i := by
  refine old.frame (h.frame.mono ?_)
  intro p hp
  unfold UserAlloc.brkArea Window at hp
  unfold DirectoryKeep Window
  omega

end Kernel.Proofs.Direct.RoleLoader
