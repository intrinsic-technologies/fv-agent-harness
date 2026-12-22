import Kernel.Proofs.ProcRecoveryLoadCoverage

namespace Kernel.Proofs.Direct.ProcRecovery
open X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader Kernel.Spec.World Kernel.Spec.Elf
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

namespace Load

def Entry (m : Ram) (info : Addr) :=
  ∃ j < headerCount m info, j < 16 ∧ Contains m j (memLoad m info 64)

variable {s ret src info va : Addr} {j : Nat} {m t : Ram}
  {i : Fin 16} {x y : View}

theorem Contains.frame (hit : Contains m j va) (hi : j < 16) (f : Frame scratch m t) :
    Contains t j va := by
  obtain ⟨ty,_,v,_,len⟩ := row_frame f j hi
  unfold Contains Check.endVal
  rw [ty,v,len]
  exact hit

theorem Entry.frame (e : Entry m info) (f : Frame scratch m t)
    (g : Frame (Window info.toNat 20) m t) (area : Inside Inputs info 20) : Entry t info := by
  have region : Inside (Window info.toNat 20) info 20 :=
    ⟨area.1,area.2.1,fun _ lo hi => ⟨lo,hi⟩⟩
  have word : Inside (Window info.toNat 20) info 8 :=
    ⟨by have := area.1; omega,area.2.1,fun _ lo hi => ⟨lo,by omega⟩⟩
  obtain ⟨j,hi,bound,hit⟩ := e
  refine ⟨j,?_,bound,?_⟩
  · have count : memLoad t (info+16) 32 = memLoad m (info+16) 32 :=
      g.load (n := 32) (region.sub 16 4 (by decide))
    rw [headerCount,count]
    exact hi
  · rw [g.load (n := 64) word]
    exact hit.frame bound f

theorem BootPost.entry (post : BootPost i s info x y) (h : Caller i s src info x)
    (e : Entry x.ram info) :
    UserMap.Small (memLoad x.ram info 64) ∧ UserMap.Mapped y.ram i (memLoad x.ram info 64) := by
  obtain ⟨_,hi,_,hit⟩ := e
  exact post.segment h hi hit

end Load

namespace Validate
variable {s ret src info : Addr} {x y z u : View} {n : BitVec 16} {a : Scan.Acc}
  {w : InitialWorld} {r : RoleLoader.Role} {D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem entryWritten (h : Caller s ret src info x) (d : Source.Module w r src x.ram)
    (start : Ready s src info x y) (hdr : HeaderBytes y.ram (r.bytes w))
    (tbl : TableBytes y.ram (r.bytes w)) (f : Frame (Scan.outside s) y.ram z.ram)
    (out : Scan.Written s info y.regs[0] a.high (Count.value y.ram) z u) :
    Load.Entry u.ram info := by
  obtain ⟨valid,j,hi,load,lo,top⟩ := stagedTable h d start hdr tbl
  have small := valid.2.1
  have bound : j < 16 := by omega
  have hit : Load.Contains y.ram j y.regs[0] := ⟨load,lo,top⟩
  have written := Scan.publish_fields (entry := y.regs[0]) (high := a.high)
    (n := Count.value y.ram) (m := z.ram) (Scan.destination h)
  dsimp only at written
  rw [← out.mem] at written
  have after : Frame scratch z.ram u.ram := by
    rw [out.mem]
    have := h.low
    have := h.afterSp
    refine (Scan.publish_frame (Scan.destination h)).mono ?_
    intro p hp
    unfold scratch Window at hp
    unfold Window
    omega
  refine ⟨j,?_,bound,?_⟩
  · rw [Load.headerCount,written.2.2,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    exact hi
  · rw [written.1]
    exact hit.frame bound ((Scan.scratch_frame h.low f).trans after)

theorem restoreCovered (h : Caller s ret src info x) (d : Source.Module w r src x.ram)
    (start : Ready s src info x y) (hdr : HeaderBytes y.ram (r.bytes w))
    (f : Frame (Scan.outside s) y.ram z.ram)
    (c : Scan.Complete s src info y.regs[0] n a z)
    (out : Scan.Written s info y.regs[0] a.high n z u)
    (entry : Load.Entry u.ram info) :
    Cert 9 u (fun t => BootPost w r s ret src info x t ∧ Load.Entry t.ram info) := by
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
  refine ⟨⟨ok,?_,ok.imageAfter h d⟩,by rw [q.mem]; exact entry⟩
  have e := (Scan.publish_fields (entry := y.regs[0]) (high := a.high) (n := n)
    (m := z.ram) (Scan.destination h)).1
  rw [q.mem,out.mem,e,start.entry]
  exact hdr.entry

theorem bootCovered (hw : valid w) (h : Caller s ret src info x)
    (d : Source.Module w r src x.ram) (pres : Present x.ram) :
    HighCert.PublicTrack w D J (cost (r.bytes w)) x
      (fun t => BootPost w r s ret src info x t ∧ Load.Entry t.ram info) := by
  unfold cost tailCost
  refine (stagePublic (D := D) (J := J) hw h d pres).bind ?_
  rintro y ⟨start,hdr,tbl⟩
  apply HighCert.PublicTrack.ofDirect
  refine (Scan.boot h d start hdr tbl).bind ?_
  rintro z ⟨f,a,c⟩
  refine (Scan.finish h c).bind (m := 9) fun u out => ?_
  exact restoreCovered h d start hdr f c out (entryWritten (a := a) h d start hdr tbl f out)

end Validate
end Kernel.Proofs.Direct.ProcRecovery
