import Harness.Proofs.ImageCallOps
import Harness.Proofs.ImageSize
import Harness.Proofs.ResetData
import Harness.Proofs.ProbeRange

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
namespace Channel
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open _root_.JobChannel.HTTPS.Agent.Low.Dispatch (procAddr_val)
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add Stationary)
variable {root ret sp : Word} {r : KernelRun} {k l : Nat} {P : Word → Prop}
variable {m m' : Ram} {slot : Fin 16}
open ForkBytes Dispatch
open Sched (M R)
variable {a b p q x y : Word} {i j n u : Nat} {src dst : Fin 16}

theorem imageDstIndex (dst : Fin 16) :
    BitVec.ofInt 64 ((0x823ee08fb823ee09#64).toInt *
      ((Roles.procAddr dst - 0x20d210).sshiftRight 4).toInt) = num dst.val := by
  revert dst
  decide

theorem imageTruncate (slot : Fin 16) : (num slot.val).setWidth 32 = BitVec.ofNat 32 slot.val := by
  revert slot
  decide

theorem imageCountCheck (o : Ordinary r) (h : Reached r k root 0x20576a)
    (di : reg (stage r k) 7 = Roles.procAddr dst) (si : reg (stage r k) 6 = Roles.procAddr src)
    (live : LiveTables (M r k)) :
    let l := k+13
    Still r k l ∧ Reached r l root (if ImageCountTooLarge (M r k) dst src then 0x2057d9 else 0x2057a9) ∧
    reg (stage r l) 0 = Roles.procAddr dst ∧ reg (stage r l) 1 = 0x20d210 ∧
    reg (stage r l) 3 = 0xfffffffffffffff4 ∧ reg (stage r l) 7 = num dst.val ∧
    (∀ j, j = 4 ∨ j = 6 ∨ j = 12 ∨ j = 13 → reg (stage r l) j = reg (stage r k) j) := by
  have a := op20576a o h
  have b := op20576d o a.dest
  have c := op205772 o b.dest
  have d := op205775 o c.dest
  have e := op205778 o d.dest
  have f := op20577c o e.dest
  have g := op205786 o f.dest
  have st := (((a.still.trans b.still).trans (c.still.trans d.still)).trans
    (e.still.trans f.still)).trans g.still
  have idx : reg (stage r (k+7)) 7 = num dst.val := by
    rw [g.val,f.val,f.other 2 (by decide),e.val,d.val,c.val,c.other 1 (by decide),b.val,
      b.other 7 (by decide),a.other 7 (by decide),di]
    exact imageDstIndex dst
  have addr : reg (stage r (k+7)) 6 = Roles.procAddr src := by
    rw [g.other 6 (by decide),f.other 6 (by decide),e.other 6 (by decide),d.other 6 (by decide),
      c.other 6 (by decide),b.other 6 (by decide),a.other 6 (by decide),si]
  have hd : (Roles.procAddr src + 760).toNat = _ := procOffset src 760 (by decide)
  have rd := op20578a o g.dest (by
    rw [addr]
    exact (live.flow (P := fun _ => False) (.plain st)).backed (by omega) (by omega))
  have pages : reg (stage r (k+8)) 2 = imagePages (M r k) src := by
    rw [rd.val,addr,stillMemLoadEq st _ 64 (by omega)]
    rfl
  have bytes := bytesOfPages o rd.dest
  have x := op205795 o bytes.dest
  have err := op205798 o x.dest
  have st' := st.trans ((rd.still.trans bytes.still).trans (x.still.trans err.still))
  have id : reg (stage r (k+11)) 8 = num dst.val := by
    rw [err.other 8 (by decide),x.val,lo,bytes.other 7 (by decide),rd.other 7 (by decide),idx,
      imageTruncate,Transfer.slotNarrow]
  obtain ⟨bd,hi⟩ := imageSizeBounds dst
  obtain ⟨cmp,flags⟩ := compareCapacity o err.dest (by
    rw [id]
    exact (live.flow (P := fun _ => False) (.plain st')).backed bd (by omega))
  have gt : cc (stage r (k+12)) 7 = decide (ImageCountTooLarge (M r k) dst src) := by
    rw [cc,flags,Transfer.greaterFlag,id,stillMemLoadEq st' _ 64 (by omega),
      err.other 2 (by decide),x.other 2 (by decide),bytes.val,pages]
    rfl
  have j := cond8 o cmp.dest 7 0x30 _ gt b2057a7 (by decide)
  have done := j.dest
  simp only [decide_eq_true_eq] at done
  refine ⟨st'.trans (cmp.still.trans j.still),done,?_,?_,?_,?_,?_⟩
  · rw [j.regs,cmp.regs,err.other 0 (by decide),x.other 0 (by decide),bytes.other 0 (by decide),
      rd.other 0 (by decide),g.other 0 (by decide),f.other 0 (by decide),e.other 0 (by decide),
      d.other 0 (by decide),c.other 0 (by decide),b.other 0 (by decide),a.val,di]
  · rw [j.regs,cmp.regs,err.other 1 (by decide),x.other 1 (by decide),bytes.other 1 (by decide),
      rd.other 1 (by decide),g.other 1 (by decide),f.other 1 (by decide),e.other 1 (by decide),
      d.other 1 (by decide),c.other 1 (by decide),b.val]
  · rw [j.regs,cmp.regs,err.val]
  · rw [j.regs,cmp.regs,err.other 7 (by decide),x.other 7 (by decide),bytes.other 7 (by decide),
      rd.other 7 (by decide),idx]
  · intro z hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals rw [j.regs,cmp.regs,err.other _ (by decide),x.other _ (by decide),bytes.other _ (by decide),
      rd.other _ (by decide),g.other _ (by decide),f.other _ (by decide),e.other _ (by decide),
      d.other _ (by decide),c.other _ (by decide),b.other _ (by decide),a.other _ (by decide)]

theorem imageArgs (o : Ordinary r) (h : Reached r k root 0x2057a9)
    (ax : reg (stage r k) 0 = Roles.procAddr dst) (cx : reg (stage r k) 1 = 0x20d210)
    (si : reg (stage r k) 6 = Roles.procAddr src) :
    Still r k (k+6) ∧ Reached r (k+6) root 0x2057bf ∧
    reg (stage r (k+6)) 14 = Roles.procAddr dst ∧ reg (stage r (k+6)) 15 = Roles.procAddr src ∧
    reg (stage r (k+6)) 6 = num src.val ∧
    (∀ j, j ≠ 0 → j ≠ 6 → j ≠ 14 → j ≠ 15 → reg (stage r (k+6)) j = reg (stage r k) j) := by
  have a := op2057a9 o h
  have b := op2057ac o a.dest
  have c := op2057af o b.dest
  have d := op2057b2 o c.dest
  have e := op2057b5 o d.dest
  have f := op2057b9 o e.dest
  refine ⟨((a.still.trans b.still).trans (c.still.trans d.still)).trans (e.still.trans f.still),
    f.dest,?_,?_,?_,?_⟩
  · rw [f.other 14 (by decide),e.other 14 (by decide),d.other 14 (by decide),c.other 14 (by decide),
      b.other 14 (by decide),a.val,ax]
  · rw [f.other 15 (by decide),e.other 15 (by decide),d.other 15 (by decide),c.other 15 (by decide),
      b.val,a.other 6 (by decide),si]
  · rw [f.val,lo,e.val,d.val,c.val,b.other 6 (by decide),a.other 6 (by decide),si,
      c.other 1 (by decide),b.other 1 (by decide),a.other 1 (by decide),cx]
    exact Transfer.recover src
  · intro j n0 n6 n14 n15
    rw [f.other j n6,e.other j n0,d.other j n0,c.other j n0,b.other j n15,a.other j n14]

theorem imageBranch (o : Ordinary r) (h : Reached r k root 0x2057c4)
    (ax : reg (stage r k) 0 = a) :
    Reached r (k+2) root (if a = 0 then 0x2057c9 else 0x2057d9) ∧
    Still r k (k+2) ∧ (∀ j, reg (stage r (k+2)) j = reg (stage r k) j) := by
  obtain ⟨t,z⟩ := op2057c4 o h
  have nz : cc (stage r (k+1)) 5 = decide (a ≠ 0) := by
    rw [Transfer.ccNotZero,z,BitVec.and_self,ax]
    exact decide_not.symm
  have j := cond8 o t.dest 5 0x10 _ nz b2057c7 (by decide)
  have d := j.dest
  simp only [decide_eq_true_eq,ne_eq,ite_not] at d
  exact ⟨d,t.still.trans j.still,fun a => (j.regs a).trans (t.regs a)⟩

theorem finishImage (o : Ordinary r) (h : Reached r k root 0x2057c9)
    (target : reg (stage r k) 14 = Roles.procAddr dst)
    (source : reg (stage r k) 15 = Roles.procAddr src)
    (live : LiveTables (M r k)) :
    Reached r (k+3) root 0x2057d9 ∧ reg (stage r (k+3)) 3 = 0 ∧
    (∀ j, j ≠ 0 → j ≠ 3 → reg (stage r (k+3)) j = reg (stage r k) j) ∧
    Flow r k (k+3) (RangeMask (fieldAt dst 760) 8) ∧
    imagePages (M r (k+3)) dst = imagePages (M r k) src := by
  have hs : (Roles.procAddr src + 760).toNat = _ := procOffset src 760 (by decide)
  have hd := fieldNat (i := 760) dst (by decide)
  have rd := op2057c9 o h (by rw [source]; exact live.backed (by omega) (by omega))
  have v : reg (stage r (k+1)) 0 = imagePages (M r k) src := by rw [rd.val,source]; rfl
  have wr : Wrote r (k+1) root 0x2057d7 (fieldAt dst 760) (reg (stage r (k+1)) 0) :=
    wrote (by omega) (by decide) (by decide)
      (store64Step o rd.dest 0x49 (by decide) 0 (.base 14 (.d32 760)) (by decide) rfl rfl b2057d0
        (by change reg (stage r (k+1)) 14 + (760#32).signExtend 64 = _
            rw [rd.other 14 (by decide),target]; rfl)
        (fieldWr (live.flow (P := fun _ => False) (.plain rd.still)) dst 760 8 (by decide)) (by omega)
        (by intro j hj; unfold RangeMask; rw [small_add (by omega)]; omega))
  have z := op2057d7 o wr.dest
  refine ⟨z.dest,z.val,?_,((Flow.plain rd.still).trans wr.flow).trans (.plain z.still),?_⟩
  · intro j n0 n3
    rw [z.other j n3,wr.regs,rd.other j n0]
  · exact (stillMemLoadEq z.still (fieldAt dst 760) 64 (by omega)).trans (wr.val.trans v)

end Channel
end JobChannel.HTTPS.Agent.Low
