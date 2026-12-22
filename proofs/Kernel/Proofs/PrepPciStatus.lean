import Kernel.Proofs.PrepPciProgram
import Kernel.Proofs.PortCodecStatus

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepPci
open X86.Machine X86Proofs Kernel.Spec.World Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {g : Setup} {x y : View} {m : Ram} {a : UInt32} {p : Pci} {v : BitVec 8}

theorem install (ip : x.pc = 0x20b58b) (sp : x.sp = 0x123fec0) (back : Low x.ram)
    (ok : g.h.Supported) : Block g x (query a) (Configured g x.ram) := by
  have matched := (size_iff g.contract).mp ((supported g.contract).mpr ok).2.2
  refine Block.bind (place_run (g := g) (a := a) ip sp back matched) ?_
  intro y p written
  rw [written.pci]
  exact Block.weaken (mapped_run (a := barAddr 5) written.ip written.sp written.kept.back ok)
    fun done => done.prepend written.kept

theorem after_mask (tests : Tests g.h) (scan : Scan g.h 32) (sp : x.sp = 0x123fec0)
    (kept : Kept 0x123fec0 m x.ram) (flag : PortCodec.MaskFlag v x y)
    (correct : v = 1 ↔ SizeCheck g.h) :
    Block g y {latch := a,bars := g.h.barMasks} (Configured g m) := by
  have stack : y.sp = 0x123fec0 := (flag.keep 4 (by decide) (by decide)).trans sp
  have k : Kept 0x123fec0 m y.ram := by rw [flag.ram]; exact kept
  refine Block.bind (reset_run (g := g) (a := a) flag.pc stack k.back) ?_
  intro z q written
  rw [written.pci]
  refine Block.bind (restored_run (g := g) (a := barAddr 5) written.ip written.sp written.kept.back) ?_
  intro t r readback
  obtain ⟨latch,rfl⟩ := readback.pci
  have status : t.regs[15].setWidth 8 = v := by rw [readback.status,written.final.2,flag.r15b]
  refine Block.cert (PortCodec.restoreFlag readback.pc readback.idx status flag.bit) ?_
  intro u checked
  have frame : Kept 0x123fec0 m u.ram := by
    rw [checked.ram]
    exact (k.trans written.kept).trans readback.kept
  have st : u.sp = 0x123fec0 := (checked.keep 4 (by decide) (by decide)).trans readback.sp
  have pc := checked.pc
  by_cases good : v = 1
  · rw [ite_eq_left good] at pc
    have ok := (supported g.contract).mp ⟨tests,scan,correct.mp good⟩
    exact Block.weaken (install (a := latch) pc st frame.back ok) fun out => out.prepend frame
  · rw [ite_eq_right good] at pc
    refine Block.done ⟨pc,st,frame,.inr ⟨(checked.keep 3 (by decide) (by decide)).trans readback.bx,
      rfl,rfl,?_⟩⟩
    exact fun ok => good (correct.mpr ((supported g.contract).mpr ok).2.2)

theorem Measured.finish (out : Measured g m x p) (tests : Tests g.h) (scan : Scan g.h 32) :
    Block g x p (Configured g m) := by
  obtain ⟨a,rfl⟩ := out.pci
  rcases out.out with ⟨pc,i,hi,idx,check⟩ | ⟨pc,bad⟩
  · refine Block.cert (PortCodec.maskFlag pc idx hi) ?_
    intro y flag
    refine after_mask tests scan out.sp out.kept flag ?_
    rw [← check]
    by_cases last : i = 5 <;> simp [last]
  · refine Block.cert (PortCodec.maskZero pc) ?_
    intro y flag
    exact after_mask tests scan out.sp out.kept flag (by simp [bad])

end Kernel.Proofs.Direct.PrepPci
