import Kernel.Proofs.PrepJoinIssue
import Kernel.Proofs.PrepJoinEarlySites
import Kernel.Proofs.PrepJoinTss
import Kernel.Proofs.EntryRestoreRepPrepResume
import Kernel.Proofs.PrepParamsBranches
import Kernel.Proofs.DirectRegs

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepJoin.Early
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.GrubBoot EntryRestore.Rep.Prep
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def Block (x : View) (Q : View → Prop) : Prop :=
  ∀ {w l orig e hw z s}, EnvValid c6iMetalLayout e → Ready w l orig e hw z s →
    Matches x (PrepCert.project s.cpu) →
    Stage e hw (PrepPlan.Safe w l orig) s (fun t => Ready w l orig e hw z t ∧
      ∃ y, Q y ∧ Matches y (PrepCert.project t.cpu))

variable {x y : View} {Q : View → Prop} {pc : Addr} {op : Form}
variable {w : InitialWorld} {l : Loader} {orig : Ram} {e : PlatformEnv} {hw : Hardware}
variable {z : X86.State Unit} {s : GrubBoot.State} {j : BootFill} {m : Ram}

theorem Block.done (out : Q x) : Block x Q := by
  intro w l orig e hw z s _ h matchView
  exact Stage.here h.safe ⟨h,x,out,matchView⟩

theorem Block.next (site : Site pc op) (ip : x.pc = pc) (g : op.guard x)
    (cont : ∀ q, inText (op.eval x q).pc ∧ Allowed (op.eval x q).write ∧
      Block ((op.eval x q).apply x) Q) : Block x Q := by
  intro w l orig e hw z s he h matchView
  apply (h.issueFrom he matchView site ip g (fun q => ⟨(cont q).1,(cont q).2.1⟩)).bind
  rintro t ⟨ready,q,mt⟩
  exact (cont q).2.2 he ready mt

def atPc (x : View) (ip : Addr) : View := {x with pc := ip}

theorem Block.start (b : Block (atPc (PrepCert.project s.cpu) pc) Q)
    (he : EnvValid c6iMetalLayout e) (h : Ready w l orig e hw z s) (ip : s.cpu.RIP = pc) :
    Stage e hw (PrepPlan.Safe w l orig) s (fun t => Ready w l orig e hw z t ∧
      ∃ y, Q y ∧ Matches y (PrepCert.project t.cpu)) :=
  b he h ⟨ip,rfl,rfl,Frame.refl _⟩

structure AtFill (j : BootFill) (m : Ram) (y : View) : Prop where
  ip : y.pc = j.pc
  di : y.regs[7] = j.ptr 0
  cx : y.regs[1] = BitVec.ofNat 64 j.count
  ax : y.regs[0].setWidth j.op.bits = j.pattern
  ram : y.ram = m

theorem AtFill.cursor (out : AtFill j m y) (mt : Matches y (PrepCert.project s.cpu))
    (h : Ready w l orig e hw z s) (es : z.ES = mkNullSeg false) :
    EntryRestore.Rep.Prep.Cursor j 0 s ∧ Frame (fun p => ¬ PrepNmi.Scratch true p) m s.cpu.external := by
  have regs : s.cpu.GPR = y.regs := mt.regs
  refine ⟨⟨by cases j <;> decide,mt.pc.trans out.ip,?_,?_,?_,?_,h.df,?_⟩,?_⟩
  · rw [regRdi,regs]
    exact out.di
  · rw [regRcx,regs]
    exact out.cx
  · rw [EntryRestore.Rep.value,regRax,regs]
    exact out.ax
  · have eq : s.cpu.ES = z.ES := congrArg (fun u : X86.State Unit => u.ES) h.stable
    rw [eq,es]
    exact ⟨rfl,rfl⟩
  · intro p hp
    apply h.bank
    have bound := j.range
    unfold BootFill.loc at bound
    unfold BootFill.area Window at hp
    change 0x100000 ≤ p.toNat ∧ p.toNat < 0x40000000
    omega
  · rw [← out.ram]
    exact mt.mem

local macro "reg_at " site:term:max " to " dest:num : tactic =>
  `(tactic| (refine Block.next $site rfl trivial fun _ => ⟨?_,trivial,?_⟩
             · change inText $dest
               unfold inText
               decide))

theorem setupTss (x : View) : Block (atPc x 0x2001f8) (AtFill .tss x.ram) := by
  reg_at ip2001f8 to 0x2001ff
  reg_at ip2001ff to 0x200201
  reg_at ip200201 to 0x200206
  refine Block.done ⟨rfl,?_,?_,?_,rfl⟩
  · change _ = (0x1202000#64)
    direct_regs [atPc,Form.xor32,Form.imm32,shortReg]
  · change _ = (13#64)
    direct_regs [atPc,Form.xor32,Form.imm32,shortReg]
  · change BitVec.setWidth 64 _ = (0#64)
    direct_regs [atPc,Form.xor32,Form.imm32,shortReg]

theorem setupIdt (x : View) : Block (atPc x 0x20025a) (AtFill .idt x.ram) := by
  reg_at ip20025a to 0x200261
  reg_at ip200261 to 0x200263
  reg_at ip200263 to 0x200268
  refine Block.done ⟨rfl,?_,?_,?_,rfl⟩
  · change _ = (0x1201000#64)
    direct_regs [atPc,Form.xor32,Form.imm32,shortReg]
  · change _ = (512#64)
    direct_regs [atPc,Form.xor32,Form.imm32,shortReg]
  · change BitVec.setWidth 64 _ = (0#64)
    direct_regs [atPc,Form.xor32,Form.imm32,shortReg]

theorem setupIo (x : View) : Block (atPc x 0x20023d) (AtFill .io x.ram) := by
  reg_at ip20023d to 0x200244
  reg_at ip200244 to 0x200246
  reg_at ip200246 to 0x20024b
  refine Block.done ⟨rfl,?_,?_,?_,rfl⟩
  · change _ = (0x1202068#64)
    direct_regs [atPc,PrepCert.Form.immByte,PrepParams.byteWrite,Form.imm32,shortReg]
  · change _ = (8193#64)
    direct_regs [atPc,PrepCert.Form.immByte,PrepParams.byteWrite,Form.imm32,shortReg]
  · change BitVec.setWidth 8 _ = (0xff#8)
    direct_regs [atPc,PrepCert.Form.immByte,PrepParams.byteWrite,Form.imm32,shortReg,
      PrepParams.low_byte]

def programTss (m : Ram) :=
  let m := memStore m 0x1202004 (0x1240000#64)
  let m := memStore m 0x1202024 (0x1220000#64)
  let m := memStore m 0x120202c (0x1209000#64)
  memStore m 0x1202066 (0x68#16)

local macro "store_at " site:term:max " to " dest:num : tactic =>
  `(tactic| (refine Block.next $site rfl trivial fun _ => ⟨?_,?_,?_⟩
             · change inText $dest
               unfold inText
               decide
             · exact ⟨by decide,by decide⟩))

theorem tssWrites (x : View) : Block (atPc x 0x200209)
    (fun y => y.pc = 0x20023d ∧ y.ram = programTss x.ram) := by
  reg_at ip200209 to 0x200210
  store_at ip200210 to 0x200218
  reg_at ip200218 to 0x20021f
  store_at ip20021f to 0x200227
  store_at ip200227 to 0x200233
  store_at ip200233 to 0x20023d
  refine Block.done ⟨rfl,?_⟩
  direct_regs [atPc,storeAx64,storeIst,storeIoBase,programTss]

end Kernel.Proofs.Direct.PrepJoin.Early
