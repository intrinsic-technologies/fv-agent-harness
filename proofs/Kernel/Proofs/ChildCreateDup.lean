import Kernel.Proofs.ChildCreateCell
import Kernel.Proofs.ProcessFilesDupValue
import Kernel.Proofs.ProcessFilesPhysical

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
namespace Kernel.Proofs.Direct.ChildCreate
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.World Kernel.Spec.Statement
open ProcessView (link)
open Direct.FsRun (Balanced TableBytes number)
open SlotModel.FsRecovery.Close (Survivors Retains)
open SlotModel.FsRun.Dup2 (RetainsExcept)
open SlotModel.FsRun.Fcntl (Alias)
open ProcessFiles

variable {m n : Ram} {p i : Fin 16} {d f : Fin 32} {row : Fin 16} {write : Bool}

omit [Kernel.Proofs.NetworkConfig] in
private theorem aliasCells (bal : Balanced n) (sv : Survivors m n)
    (eq : ramReadU16 n (Transport.fdAddr link i d) =
      ramReadU16 m (Transport.fdAddr link p f)) :
    Cell n i d row write ↔ Cell m p f row write := by
  have num : number n i d = number m p f := congrArg UInt16.toNat eq
  unfold Cell
  apply exists_congr
  intro o
  constructor
  · rintro ⟨idx,kind,obj⟩
    obtain ⟨k,a⟩ := surviving_fields (o := o) sv (bal.holds i d o idx)
    rw [k] at kind
    rw [a] at obj
    exact ⟨num.symm.trans idx,kind,obj⟩
  · rintro ⟨idx,kind,obj⟩
    have live := bal.holds i d o (num.trans idx)
    obtain ⟨k,a⟩ := surviving_fields (o := o) sv live
    rw [k,a]
    exact ⟨num.trans idx,kind,obj⟩

omit [Kernel.Proofs.NetworkConfig] in
private theorem priorCell (bal : Balanced n)
    (chan : Retains m n ∨ ∃ dst old : Fin 32, RetainsExcept p dst m n ∧ Alias m n p dst old)
    (h : Cell n i f row write) :
    Cell m i f row write ∨ i = p ∧ ∃ old, Cell m i old row write := by
  rcases chan with kept | ⟨dst,src,other,alias⟩
  · exact .inl ((aliasCells bal kept.files (kept.slot i f h.nonzero).1).mp h)
  by_cases same : (i,f) = (p,dst)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    exact .inr ⟨rfl,src,(aliasCells bal other.files alias.number).mp h⟩
  exact .inl ((aliasCells bal other.files (other.slot i f same h.nonzero).1).mp h)

open Kernel.Proofs.Checked.Execution

private theorem atDup {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b c : PlatformState} {j t : Nat} {ip : Addr}
    (bal : Balanced (traceWith e sig b j).cpu.external)
    (ans : DupAt w e sig b j p ip t c) :
    DupBindings (traceWith e sig b j) c p := by
  obtain ⟨_,_,_,src,_,h,_,_,_,_,_,fresh,hd,mt,_,_,_,_,_,_,_,v,post,ex,_,vm⟩ := ans
  have before := DupAt.enter src fresh hd mt
  have last : Frame TableBytes v.ram c.cpu.external :=
    vm.mem.mono fun _ hp => FsRun.Records.input (TableBytes.records hp)
  have after := ex.runtime.balanced
  have sv : Survivors (view h).ram v.ram := by
    rcases ex.chan with kept | ⟨_,_,kept,_⟩ <;> exact kept.files
  constructor
  · intro r wr held
    obtain ⟨f,eq,cell⟩ := held.cell
    have old : (view h).regs[6] = (traceWith e sig b j).cpu.GPR[7] := by
      rw [mt.regs]
      exact (hd.args 0).2.1.trans (fresh.user _ src.origin.regs).2.1
    have new : (view h).regs[2] = (traceWith e sig b j).cpu.GPR[6] := by
      rw [mt.regs]
      exact (hd.args 0).2.2.1.trans (fresh.user _ src.origin.regs).2.2.1
    have ax : c.cpu.GPR[0] = v.regs[0] := by change (view c).regs[0] = _; rw [vm.regs]
    rcases dupAlias (f := f) (by rw [old]; exact eq) post with bad | ⟨ok,d,dst,alias⟩
    · exact .inl (ax.trans bad)
    have target := (aliasCells after sv alias).mpr ((table_cell before).mpr cell)
    have place := dst.trans (congrArg BitVec.toNat new)
    obtain ⟨o,idx,kind,obj⟩ := (table_cell last).mpr target
    have live := after.holds p d o ((table_number last p d).symm.trans idx)
    have refs := LoaderSpan.word32 last (Transport.openFileAddr link o.val)
      (fun k hk => (TableBytes.file o).byte k (by omega))
    exact .inr ⟨ax.trans (ok.trans new),d,o,place,⟨idx,fun zero => live (refs.symm.trans zero)⟩,kind,obj⟩
  · intro i fd r wr held
    obtain ⟨f,rfl,cell⟩ := held.cell
    rcases priorCell after ex.chan ((table_cell last).mp cell) with prior | ⟨eq,old,prior⟩
    · exact .inl (Cell.binding bal ((table_cell before).mp prior))
    exact .inr ⟨eq,old.val,Cell.binding bal ((table_cell before).mp prior)⟩

end Kernel.Proofs.Direct.ChildCreate

namespace Kernel.Proofs.Direct.ChildCreate
open Kernel.Spec.Execution Kernel.Spec.Guarantees ProcessFiles

theorem dupTransfer : DupTransfer := by
  intro w e sig b j t p hb cov call nr app
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono app.order) call
  have pre := sim.state (cov.mono (Nat.le_of_lt app.order))
  have seen := app.pc
  rw [sim.state cov] at seen
  obtain ⟨m,le,applied,ans⟩ := dupResult ent issued (by rw [← pre]; exact nr) app.order (.inr seen)
  have same := unique (physicalApplied sim (cov.mono le) applied) app
  subst m
  rw [pre,sim.state cov]
  exact atDup ent.src.resources.tables.balanced ans

end Kernel.Proofs.Direct.ChildCreate
