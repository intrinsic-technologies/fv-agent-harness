import Kernel.Proofs.ChildVectorWrite
import Kernel.Proofs.ProcessPipeCallCommit
import Kernel.Proofs.UserImageRunActual

namespace Kernel.Proofs.Direct.ChildVector
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.KernelObjects.FdPipe (slotNumber)
open Kernel.Proofs.Direct.PrepCopy
open Kernel.Proofs.Direct.SlotModel.DwordCompare
open Kernel.Proofs.Direct.ProcessPipeCall (fields countKeep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

variable {w : InitialWorld} {i p q : Fin 16} {sp ret : Addr} {x y : View}

theorem selectedBack (ch : FsRun.SameChannels x.ram y.ram)
    (fd : y.regs[6] = x.regs[6]) (sel : selected16 y.ram i y.regs[6] p true) :
    selected16 x.ram i x.regs[6] p true := by
  obtain ⟨d,k,num,slot,tag,obj⟩ := sel
  refine ⟨d,k,fd.symm.trans num,?_,?_,?_⟩
  · rw [FsRun.slot_read,FsRun.fd_low,ch.fd,← FsRun.fd_low,← FsRun.slot_read]
    exact slot
  · apply BitVec.eq_of_toNat_eq
    rw [(fields x.ram k).1,ch.kind k,← (fields y.ram k).1,tag]
  · rw [(fields x.ram k).2,ch.obj k,← (fields y.ram k).2,obj]

theorem selectedForward (ch : FsRun.SameChannels x.ram y.ram)
    (fd : y.regs[6] = x.regs[6]) (sel : selected16 x.ram i x.regs[6] p true) :
    selected16 y.ram i y.regs[6] p true :=
  selectedBack ⟨fun i d => (ch.fd i d).symm, fun k => (ch.refs k).symm,
    fun k => (ch.kind k).symm,fun k => (ch.obj k).symm,fun k => (ch.used k).symm⟩ fd.symm sel

private theorem sameFile {d f : Fin 32} {k o : Fin 128}
    (left : x.regs[6] = bump d.val) (right : x.regs[6] = bump f.val)
    (first : slotNumber x.ram i d = k.val + 1) (second : slotNumber x.ram i f = o.val + 1) :
    k = o := by
  have eq := congrArg BitVec.toNat (left.symm.trans right)
  simp only [bump,BitVec.toNat_ofNat] at eq
  have df : d = f := Fin.ext (by omega)
  subst f
  exact Fin.ext (Nat.add_right_cancel (first.symm.trans second))

theorem selectedUnique (one : selected16 x.ram i x.regs[6] p true)
    (two : selected16 x.ram i x.regs[6] q true) : p = q := by
  obtain ⟨_,k,d,first,_,obj⟩ := one
  obtain ⟨_,o,f,second,_,obj'⟩ := two
  have eq := sameFile d f first second
  subst o
  exact Fin.ext (obj.symm.trans obj')

theorem selectedLow (sel : selected16 x.ram i x.regs[6] p true)
    (out : Write.RawPost w x i sp ret y) : Write.LowReturn x i sp ret y := by
  rcases out with low | ⟨o,_,file⟩
  · exact low
  obtain ⟨_,k,d,first,tag,_⟩ := sel
  obtain ⟨_,f,second⟩ := file.reg.slot
  have eq := sameFile d f first second
  subst o
  exact absurd (tag.symm.trans file.reg.tag) (by decide)

def Progress (x y : View) (p : Fin 16) : Prop :=
  ((y.regs[0] = Write.block ∨ y.regs[0].msb = true) ∧ Pipe.count y.ram p = Pipe.count x.ram p) ∨
    (y.regs[0].toNat ≤ Write.count x.regs[1] ∧
      (Pipe.count y.ram p).toNat = (Pipe.count x.ram p).toNat + y.regs[0].toNat)

theorem scalarProgress (src : Write.Source w i sp ret x)
    (sel : selected16 x.ram i x.regs[6] p true) (out : Write.LowReturn x i sp ret y) :
    Progress x y p := by
  have lo := src.area.lo
  have hi := src.area.hi
  have lower := src.area.lower
  have a80 : (sp+80).toNat = sp.toNat + 80 := addr_sum sp 80 (by omega)
  cases out with
  | stop v vals h =>
    have same := countKeep (h.frame.mono (by
      intro r hr win
      unfold FsRun.Records at hr
      unfold Window at win
      omega)) p
    unfold Progress
    rw [h.ax,same]
    rcases vals with rfl | rfl | rfl | rfl
    · exact .inl ⟨.inr (by decide),rfl⟩
    · exact .inl ⟨.inr (by decide),rfl⟩
    · exact .inr ⟨Nat.zero_le _,rfl⟩
    · exact .inl ⟨.inl rfl,rfl⟩
  | fail _ h =>
    refine .inl ⟨.inr (by rw [h.out.ax]; decide),countKeep (h.frame.mono ?_) p⟩
    intro r hr spill
    unfold FsRun.Records at hr
    unfold Write.spill Window at spill
    omega
  | pipe row path _ _ _ _ h =>
    have eq := selectedUnique (q := row) sel path.live
    subst row
    refine .inr ?_
    rw [h.out.ax,Write.size,Write.countNat]
    exact ⟨Nat.le_refl _,h.progress⟩

theorem scalarReads (src : Write.Source w i sp ret x) (out : Write.LowReturn x i sp ret y) :
    Frame (UserState.Reads i) x.ram y.ram := by
  have lo := src.area.lo
  have hi := src.area.hi
  have lower := src.area.lower
  have a80 : (sp+80).toNat = sp.toNat + 80 := addr_sum sp 80 (by omega)
  intro r hr
  have bounds := hr.bounds
  cases out with
  | stop _ _ h =>
    exact h.frame r (by unfold Window; omega)
  | fail _ h =>
    exact h.frame r (by unfold Write.spill Window; omega)
  | pipe row _ _ _ _ _ h =>
    have dn := Pipe.data_nat (p := row)
    have cn := Pipe.count_nat (p := row)
    have cb := Write.countBound x.regs[1]
    have kb : Write.kbuf.toNat = 0x629980 := rfl
    apply h.frame r
    simp only [Write.buffered,Write.spill,Pipe.outsideWrite,Window]
    omega

end Kernel.Proofs.Direct.ChildVector
