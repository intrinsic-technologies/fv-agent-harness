import Kernel.Proofs.BorrowFormsTail

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.KeyHandoff
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.PageTable (privatePage)
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {w w' : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {online : Bool}
variable {a b b' c d x y z : PlatformState} {i j j' k m n : Nat} {o r : StepObs}

variable {pc next : Addr} {reg : BitVec 5} {op : Form}

def xorClear (r : BitVec 5) (regs : Regs) := Vector.set regs (gprIndex r) 0

structure XorSite (pc next : Addr) (reg : BitVec 5) (op : Form) : Prop where
  site : Site pc op
  skip : pc ≠ KernelLinkMap.pinned.execCloexecPc
  off : gprIndex reg ≠ gprIndex 4
  guard : ∀ v, op.guard v
  book : op.book = record op.bytes.length (.bits 1) (fun _ => false)
  effect : ∀ (x : View) (q : Sample), x.pc = pc → op.eval x q =
    ⟨next,xorClear reg x.regs,
      (Borrow.wipeFlags (oracleBit q.oracle)).store (clearStatusFlags x.flags),.none⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem XorSite.ofRaw (site : Site pc op) (skip : pc ≠ KernelLinkMap.pinned.execCloexecPc)
    (off : gprIndex reg ≠ gprIndex 4) (guard : ∀ v, op.guard v)
    (book : op.book = record op.bytes.length (.bits 1) (fun _ => false))
    (advance : pc + BitVec.ofNat 64 op.bytes.length = next)
    (raw : ∀ (x : View) (q : Sample), op.eval x q =
      let v := (x.reg reg).setWidth 32
      let out := xorSpec (oracleBit q.oracle) v v
      ⟨x.pc + BitVec.ofNat 64 op.bytes.length,x.put reg (out.1.setWidth 64),
        out.2.store x.flags,.none⟩) : XorSite pc next reg op := by
  refine ⟨site,skip,off,guard,book,?_⟩
  intro v q ip
  rw [raw,ip,advance]
  dsimp only
  rw [Borrow.wipe_alu]
  simp only [xorSpec,BitVec.xor_self]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem xor208c33 : XorSite 0x208c33 0x208c35 7 (Form.xor32 0xff) :=
  .ofRaw Borrow.ip208c33 (by decide) (by decide) (fun _ => trivial) rfl rfl (fun _ _ => rfl)

omit [Kernel.Proofs.NetworkConfig] in
theorem xor208c35 : XorSite 0x208c35 0x208c37 6 (Form.xor32 0xf6) :=
  .ofRaw Borrow.ip208c35 (by decide) (by decide) (fun _ => trivial) rfl rfl (fun _ _ => rfl)

omit [Kernel.Proofs.NetworkConfig] in
theorem xor208c37 : XorSite 0x208c37 0x208c39 2 (Form.xor32 0xd2) :=
  .ofRaw Borrow.ip208c37 (by decide) (by decide) (fun _ => trivial) rfl rfl (fun _ _ => rfl)

omit [Kernel.Proofs.NetworkConfig] in
theorem xor208c39 : XorSite 0x208c39 0x208c3b 1 (Form.xor32 0xc9) :=
  .ofRaw Borrow.ip208c39 (by decide) (by decide) (fun _ => trivial) rfl rfl (fun _ _ => rfl)

omit [Kernel.Proofs.NetworkConfig] in
theorem xor208c3b : XorSite 0x208c3b 0x208c3e 8 (PrepCert.Form.xor32X 0x45 0xc0) :=
  .ofRaw Borrow.ip208c3b (by decide) (by decide) (fun _ => trivial) rfl rfl (fun _ _ => rfl)

omit [Kernel.Proofs.NetworkConfig] in
theorem xor208c3e : XorSite 0x208c3e 0x208c41 9 (PrepCert.Form.xor32X 0x45 0xc9) :=
  .ofRaw Borrow.ip208c3e (by decide) (by decide) (fun _ => trivial) rfl rfl (fun _ _ => rfl)

omit [Kernel.Proofs.NetworkConfig] in
theorem xor208c41 : XorSite 0x208c41 0x208c44 10 (PrepCert.Form.xor32X 0x45 0xd2) :=
  .ofRaw Borrow.ip208c41 (by decide) (by decide) (fun _ => trivial) rfl rfl (fun _ _ => rfl)

omit [Kernel.Proofs.NetworkConfig] in
theorem xor208c44 : XorSite 0x208c44 0x208c47 11 (PrepCert.Form.xor32X 0x45 0xdb) :=
  .ofRaw Borrow.ip208c44 (by decide) (by decide) (fun _ => trivial) rfl rfl (fun _ _ => rfl)

omit [Kernel.Proofs.NetworkConfig] in
theorem xor208c47 : XorSite 0x208c47 0x208c49 0 (Form.xor32 0xc0) :=
  .ofRaw Borrow.ip208c47 (by decide) (by decide) (fun _ => trivial) rfl rfl (fun _ _ => rfl)

structure XorEffect (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (a c : PlatformState) (next : Addr) (reg : BitVec 5) (op : Form) : Prop where
  ip : c.cpu.RIP = next
  regs : c.cpu.GPR = xorClear reg a.cpu.GPR
  flags : c.cpu.RFLAGS = (Borrow.wipeFlags (oracleBit (reading e sig op i a).oracle)).store
    (clearStatusFlags a.cpu.RFLAGS)
  recordEq : residue c.cpu =
    record op.bytes.length (.bits 1) (fun _ => false) (eraseBus (input e (raiseSignal (sig i) a)))
  frame : Frame (Resume.StableByte w) a.cpu.external c.cpu.external
  stores : storesAt e (raiseSignal (sig i) a) = []

theorem XorSite.result (s : XorSite pc next reg op) (wit : Live.Witness w e sig pc op i a c o) :
    XorEffect w e sig i a c next reg op := by
  let u := raiseSignal (sig i) a
  letI : Bindings := bindAt e u
  have ready := wit.ready.raise (sig i)
  have ip : u.cpu.RIP = pc := (congrArg View.pc (view_raise (sig i) a)).trans wit.ip
  have bytes : Encoded (input e u).RIP op.bytes := by rw [show (input e u).RIP = pc from ip]; exact s.site.bytes
  obtain ⟨_,t,actual,book,_⟩ := s.site.checked u.tsc rfl (input e u)
    (ready.cpu.cpuInput wit.clear) ready.cpu.vmx bytes (s.guard _)
  obtain ⟨v,issue,svc⟩ := wit.service
  have eq := RunSecurity.bus_unique (show BusStep e u t from actual) issue.uniform.1
  subst t
  have value := wit.result
  have eval := s.effect (view a) (reading e sig op i a) wit.ip
  rw [eval] at value
  refine ⟨value.pc,value.regs,value.flags,?_,?_,?_⟩
  · rw [s.book] at book
    exact (congrArg residue svc.cpu).trans book
  · have frame := svc.frame
    rw [issue.ram,eval] at frame
    change Frame _ (raiseSignal (sig i) a).cpu.external c.cpu.external at frame
    rw [(raised_fields (sig i) a).2.2.2.2.1] at frame
    exact frame.mono fun _ hp => hp.2
  · rw [issue.uniform.1.stores,issue.raw.bus,eval]
    rfl

end Kernel.Proofs.Direct.KeyHandoff
