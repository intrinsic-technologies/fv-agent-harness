import Harness.Proofs.CopyWalk
import Harness.Proofs.CopyPages

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}
open Device
variable {k : Nat} {v : BitVec n} {bus : Device.Bus}

open X86Proofs.VM Loop
namespace Transfer
open Startup Startup.Window
variable {u l j pos : Nat} {mem mem' : Ram} {buf : Word}
variable {who : Fin 16} {live : Present}
open _root_.JobChannel.Harness (chunkMax)
open Pipes (Over Static Above)
open JobChannel.HTTPS.Agent.Low.Direct (atOffset atLoop atCheckedPC)
variable {d : Bool} {sp ret hub : Word}
open JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Batch Moved Mapped Place virtualAt stackBelow)
variable {entry : Nat} {src dst : Nat → Word}

open HybridBytes

theorem findRoot (o : Ordinary r) (cur : Cursor r k root who d buf hub n)
    (pos : 0 < n) (cap : n ≤ 4096) :
    Block r k 4 root (atLoop d 0x205a00) [6,7] ∧
    (reg (stage r (k+4)) 7).setWidth 32 = BitVec.ofNat 32 who.val ∧
    reg (stage r (k+4)) 6 = buf := by
  have head := cur.test o cap
  simp only [Nat.ne_of_gt pos,↓reduceIte] at head
  have addr : reg (stage r (k+2)) 5 + 0xffffffffffffffcc = reg (stage r k) 4 + 12 := by
    rw [head.kept 5 (by decide),cur.bp,BitVec.add_assoc]; rfl
  have slot := cur.idx.above (mem' := (r.state (k+2)).cpu.external) (.plain head.still.frame)
  have index := loadIndex o head.dest (by cases d; exact b2059fa; exact b205c2a)
    (by rw [addr]; exact slot.read)
  have src := copyAddress (d := d) o (p := atLoop d 0x2059fd) (rebase index.dest (by cases d <;> rfl))
    (by cases d; exact b2059fd; exact b205c2d)
  refine ⟨⟨(head.still.trans index.still).trans src.still,rebase src.dest (by cases d <;> rfl),?_⟩,
    ?_,?_⟩
  · intro j nj
    rw [src.other j (fun eq => nj (by rw [eq]; decide)),
      index.other j (fun eq => nj (by rw [eq]; decide)),head.kept j (by simp)]
  · rw [src.other 7 (by decide),index.val,addr,slot.value,trim32]
  · rw [src.val,index.other _ (by cases d <;> decide),head.kept _ (by simp),cur.bx]

theorem findLeaf (o : Ordinary r) (h : Reached r k root (atLoop d 0x205a00))
    (ptr : reg (stage r k) 4 = sp) (room : Space (r.state k).cpu.external sp 2) :
    Pushed r k root 0x207b90 (sp-8) (atLoop d 0x205a05) := by
  cases d
  · exact Low.call o (p := 0x205a00) h (by rw [ptr]) room.fst 0x218b b205a00 (by decide)
  · exact Low.call o (p := 0x205c30) h (by rw [ptr]) room.fst 0x1f5b b205c30 (by decide)

theorem translated (o : Ordinary r) (h : Reached r k root (atLoop d 0x205a05))
    (value : reg (stage r k) 0 = userAt (homeOf who) buf) (mapped : IsMapped live buf.toNat) :
    Block r k 3 root (atLoop d 0x205a0d) [12] ∧
      reg (stage r (k+3)) 12 = userAt (homeOf who) buf := by
  have saved := keepPhysical o h (by cases d; exact b205a05; exact b205c35)
  obtain ⟨test,z⟩ := testAnswer o (p := atLoop d 0x205a08) (rebase saved.dest (by cases d <;> rfl))
    (by cases d; exact b205a08; exact b205c38)
  have nz : userAt (homeOf who) buf ≠ 0 := by
    intro eq
    have lower := (placeUser who mapped).1
    rw [eq] at lower
    exact (by decide : ¬2^32 ≤ (0#64).toNat) lower
  have ne : cc (stage r (k+2)) 4 = false := by
    rw [z,saved.other 0 (by decide),value,decide_eq_false nz]
  have go := cond8 o (p := atLoop d 0x205a0b) (rebase test.dest (by cases d <;> rfl))
    4 0xe3 false ne (by cases d; exact b205a0b; exact b205c3b) (by cases d <;> decide)
  refine ⟨⟨(saved.still.trans test.still).trans go.still,rebase go.dest (by cases d <;> rfl),?_⟩,?_⟩
  · intro j nj
    rw [go.regs,test.regs,saved.other j (by simpa using nj)]
  · rw [go.regs,test.regs,saved.val,value]

end Transfer
end JobChannel.HTTPS.Agent.Low
