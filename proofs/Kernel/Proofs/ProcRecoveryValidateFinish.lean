import Kernel.Proofs.ProcRecoveryScanWrite

namespace Kernel.Proofs.Direct.ProcRecovery.Validate
open X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader Kernel.Spec.World Kernel.Spec.Elf
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def keep (s info p : Addr) := outside s p ∧ ¬ Window info.toNat 20 p

structure Success (s ret src info : Addr) (x y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = s+160
  bx : y.regs[3] = x.regs[3]
  bp : y.regs[5] = x.regs[5]
  r12 : y.regs[12] = x.regs[12]
  r13 : y.regs[13] = x.regs[13]
  r14 : y.regs[14] = x.regs[14]
  r15 : y.regs[15] = x.regs[15]
  result : y.regs[0] = 0
  valid : ValidatedElf y.ram (elfSrcSize y.ram src) info
  frame : Frame (keep s info) x.ram y.ram

structure BootPost (w : InitialWorld) (r : RoleLoader.Role) (s ret src info : Addr)
    (x y : View) : Prop extends Success s ret src info x y where
  entry : (memLoad y.ram info 64).toNat = elfEntry (r.bytes w)
  image : Source.Module w r src y.ram

variable {s ret src info entry : Addr} {x y z u : View} {n : BitVec 16} {a : Scan.Acc}
  {w : InitialWorld} {r : RoleLoader.Role}

theorem Success.imageAfter (post : Success s ret src info x y) (h : Caller s ret src info x)
    (d : Source.Module w r src x.ram) : Source.Module w r src y.ram := by
  have := h.low
  have := h.afterSp
  have := h.separate
  refine d.frame (post.frame.mono ?_) (post.frame.mono ?_) h.input.2.1 h.input.1
  · intro p a
    have := RoleLoader.region_area r p a
    unfold RoleLoader.Area at this
    unfold keep outside scratch Window
    omega
  · intro p a
    unfold Window at a
    unfold keep outside scratch Window
    omega

theorem restoreSuccess (h : Caller s ret src info x) (d : Source.Module w r src x.ram)
    (start : Ready s src info x y) (hdr : HeaderBytes y.ram (r.bytes w))
    (f : Frame (Scan.outside s) y.ram z.ram)
    (c : Scan.Complete s src info y.regs[0] n a z)
    (out : Scan.Written s info y.regs[0] a.high n z u) :
    Cert 9 u (BootPost w r s ret src info x) := by
  have := h.low
  have := h.high
  have := h.afterSp
  have off : (s+104).toNat = s.toNat+104 := addr_sum s 104 (by omega)
  have write : Frame (fun p => ¬ Window info.toNat 20 p) z.ram u.ram := by
    rw [out.mem]
    exact Scan.publish_frame (Scan.destination h)
  have stack : Frame (Window (s+104).toNat 56) y.ram u.ram := by
    refine (f.mono ?_).trans (write.mono ?_)
    · intro p a
      unfold Window at a
      unfold Scan.outside Window
      omega
    · intro p a b
      unfold Window at a b
      omega
  have words := (h.restore start.frame).frame h.saved stack
  have fr : Frame (keep s info) x.ram u.ram := by
    refine ((h.frame start.frame).mono fun _ (a : keep s info _) => a.1).trans
      ((f.mono ?_).trans (write.mono fun _ a => a.2))
    intro p a
    unfold keep outside Window at a
    unfold Scan.outside Window
    omega
  refine (leave h out.pc out.sp words).weaken fun t q => ?_
  have ok : Success s ret src info x t := ⟨q.pc,q.sp,q.bx,q.bp,q.r12,q.r13,q.r14,q.r15,
    q.ax.trans out.code,by rw [q.mem]; exact out.valid h c,by rw [q.mem]; exact fr⟩
  refine ⟨ok,?_,ok.imageAfter h d⟩
  have e := (Scan.publish_fields (entry := y.regs[0]) (high := a.high) (n := n)
    (m := z.ram) (Scan.destination h)).1
  rw [q.mem,out.mem,e,start.entry]
  exact hdr.entry

def tailCost (b : ByteArray) := Scan.scanCost b + (18 + 9)

theorem finish (h : Caller s ret src info x) (d : Source.Module w r src x.ram)
    (start : Ready s src info x y) (hdr : HeaderBytes y.ram (r.bytes w))
    (tbl : TableBytes y.ram (r.bytes w)) :
    Cert (tailCost (r.bytes w)) y (BootPost w r s ret src info x) := by
  unfold tailCost
  refine (Scan.boot h d start hdr tbl).bind ?_
  rintro z ⟨f,a,c⟩
  exact (Scan.finish h c).bind (m := 9) fun _ out => restoreSuccess h d start hdr f c out

def cost (b : ByteArray) := stageCost b + tailCost b

end Kernel.Proofs.Direct.ProcRecovery.Validate
