import Kernel.Proofs.ProcessLaunchHeaders
import Kernel.Proofs.ProcRecoveryLoadEntry

namespace Kernel.Proofs.Direct.ProcRecovery.Validate
open X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader Kernel.Spec.World Kernel.Spec.Elf
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Guarantees
open ProcessLaunch
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {s ret src info : Addr} {x y z u : View} {n : BitVec 16} {a : Scan.Acc}
  {w : InitialWorld} {r : RoleLoader.Role} {D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem headersWritten (h : Caller s ret src info x) (d : Source.Module w r src x.ram)
    (hdr : HeaderBytes y.ram (r.bytes w))
    (tbl : TableBytes y.ram (r.bytes w)) (f : Frame (Scan.outside s) y.ram z.ram)
    (out : Scan.Written s info y.regs[0] a.high (Count.value y.ram) z u) :
    Headers u.ram info (r.bytes w) := by
  have written := Scan.publish_fields (entry := y.regs[0]) (high := a.high)
    (n := Count.value y.ram) (m := z.ram) (Scan.destination h)
  dsimp only at written
  rw [← out.mem] at written
  refine ⟨d.image.elf,?_,tableKeep d.image.elf tbl ((Scan.scratch_frame h.low f).trans ?_)⟩
  · have count : (Count.value y.ram).toNat = elfPhCount (r.bytes w) := hdr.count
    rw [Load.headerCount,written.2.2,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    exact count
  · rw [out.mem]
    have := h.low
    have := h.afterSp
    refine (Scan.publish_frame (Scan.destination h)).mono ?_
    intro p hp
    unfold scratch Window at hp
    unfold Window
    omega

theorem restoreHeaders (h : Caller s ret src info x) (d : Source.Module w r src x.ram)
    (start : Ready s src info x y) (hdr : HeaderBytes y.ram (r.bytes w))
    (f : Frame (Scan.outside s) y.ram z.ram)
    (c : Scan.Complete s src info y.regs[0] n a z)
    (out : Scan.Written s info y.regs[0] a.high n z u)
    (entry : Load.Entry u.ram info) (headers : Headers u.ram info (r.bytes w)) :
    Cert 9 u (fun t => BootPost w r s ret src info x t ∧ Load.Entry t.ram info ∧ Headers t.ram info (r.bytes w)) := by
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
  refine ⟨⟨ok,?_,ok.imageAfter h d⟩,by rw [q.mem]; exact entry,by rw [q.mem]; exact headers⟩
  have e := (Scan.publish_fields (entry := y.regs[0]) (high := a.high) (n := n)
    (m := z.ram) (Scan.destination h)).1
  rw [q.mem,out.mem,e,start.entry]
  exact hdr.entry

theorem bootHeaders (hw : valid w) (h : Caller s ret src info x)
    (d : Source.Module w r src x.ram) (pres : Present x.ram) :
    HighCert.PublicTrack w D J (cost (r.bytes w)) x
      (fun t => BootPost w r s ret src info x t ∧ Load.Entry t.ram info ∧ Headers t.ram info (r.bytes w)) := by
  unfold cost tailCost
  refine (stagePublic (D := D) (J := J) hw h d pres).bind ?_
  rintro y ⟨start,hdr,tbl⟩
  apply HighCert.PublicTrack.ofDirect
  refine (Scan.boot h d start hdr tbl).bind ?_
  rintro z ⟨f,a,c⟩
  refine (Scan.finish h c).bind (m := 9) fun u out => ?_
  exact restoreHeaders h d start hdr f c out (entryWritten (a := a) h d start hdr tbl f out)
    (headersWritten (a := a) h d hdr tbl f out)

end Kernel.Proofs.Direct.ProcRecovery.Validate
