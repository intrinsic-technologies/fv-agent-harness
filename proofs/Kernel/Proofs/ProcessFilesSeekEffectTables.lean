import Kernel.Proofs.ProcessFilesSeekEffectTablesSpec
import Kernel.Proofs.ProcessFilesSeekPhysical

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open ProcessView.Files (Description)
open SlotModel.DwordCompare.Write (position setPosition positionSet)
open SlotModel.SysSeek (Decision ReadByte arithmetic regular classify resolve choose rowRead)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {m n : Ram}

theorem Regular.Tables.positions (old : Regular.Tables m) (fr : Frame FsRun.TableBytes m n)
    (pos : ∀ k : Description, ofKind m k.val = 1 →
      (position n k).toNat < 2^63 ∨ position n k = position m k) :
    Regular.Tables n := by
  have eq := metaTable fr
  constructor
  · intro u live
    rw [← eq.id u.isLt] at live
    unfold Regular.Node
    rw [← eq.mode u.isLt,← eq.size u.isLt]
    exact old.nodes u live
  · intro k busy u obj
    have kind : ofKind n k.val = ofKind m k.val :=
      fr.load (n := 32) ((FsRun.TableBytes.file k).sub 4 4 (by decide))
    have key : ofObj n k.val = ofObj m k.val :=
      fr.load (n := 32) ((FsRun.TableBytes.file k).sub 8 4 (by decide))
    rw [FsRun.TableBytes.ofile fr] at busy
    rw [key] at obj
    have row := old.rows k busy u obj
    unfold Regular.Row
    rw [kind,← eq.mode u.isLt]
    refine ⟨fun one => ⟨(row.1 one).1,?_⟩,row.2⟩
    rcases pos k one with low | same
    · exact low
    rw [same]
    exact (row.1 one).2

private def Bounded (q : Decision) : Prop :=
  q.write = none ∨ q.result.toNat < 2^63

private theorem boundedArithmetic (k : Description) (count : Nat) (base delta : Addr) :
    Bounded (arithmetic k count base delta) := by
  unfold arithmetic
  split
  · exact .inl rfl
  split
  · exact .inl rfl
  rename_i ok
  right
  change (base + delta).toNat < 2^63
  rw [BitVec.toInt_eq_toNat_cond] at ok
  split at ok <;> omega

private theorem boundedChoice (m : Ram) (i : Fin 16) (fd delta whence : Addr) :
    Bounded (choose m i fd delta whence) := by
  unfold choose
  split
  · unfold resolve
    split
    · unfold classify
      split
      · unfold regular
        split
        · exact boundedArithmetic _ _ _ _
        split
        · exact boundedArithmetic _ _ _ _
        split
        · exact boundedArithmetic _ _ _ _
        exact .inl rfl
      split
      · split
        · exact .inr (by decide : (0 : Addr).toNat < 2^63)
        exact .inl rfl
      exact .inl rfl
    exact .inl rfl
  exact .inl rfl

private theorem positionOther (m : Ram) (o k : Description) (v : Addr) (ne : k ≠ o) :
    position (setPosition m o v) k = position m k := by
  have addr (r : Description) :
      (ofileAddr r.val + 16).toNat = 0x211d60 + 24*r.val + 16 := by
    have rk : (ofileAddr r.val).toNat = 0x211d60 + 24*r.val := FsRun.file_nat r.isLt
    exact (addr_sum (ofileAddr r.val) 16 (by omega)).trans (congrArg (· + 16) rk)
  unfold position setPosition
  apply read_past
  unfold Separate
  rw [addr o,addr k]
  have distinct : k.val ≠ o.val := fun h => ne (Fin.ext h)
  omega

private theorem seekUpdate {q : Decision} (old : Regular.Tables m) (low : Bounded q)
    (fr : Frame ReadByte (q.update m) n) : Regular.Tables n := by
  apply old.positions ((q.fields _).trans (fr.mono fun _ hp => .inl hp))
  intro k _
  have after : position n k = position (q.update m) k := rowRead fr k 16 64 (by decide)
  rw [after,Decision.update]
  cases hw : q.write with
  | none => exact .inr rfl
  | some o =>
    by_cases eq : k = o
    · subst k
      left
      rw [positionSet]
      rcases low with no | ok
      · rw [hw] at no
        contradiction
      exact ok
    exact .inr (positionOther m o k q.result eq)

variable [Kernel.Proofs.NetworkConfig]

theorem SeekAt.tables {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j : Nat} {i : Fin 16} {ip : Addr} {t : Nat} {c : PlatformState}
    (ans : SeekAt w e sig b j i ip t c)
    (old : Regular.Tables (traceWith e sig b j).cpu.external) :
    Regular.Tables c.cpu.external := by
  obtain ⟨_,_,_,src,_,_,x,_,_,start,_,_,_,_,_,_,_,_,_,v,ret,vm⟩ := ans
  have pre : Frame ReadByte (traceWith e sig b j).cpu.external x.ram :=
    (src.frame.mono fun _ hp => ReadByte.input hp).trans
      (start.frame.mono fun _ hp => SlotModel.SysSeek.onReads i hp)
  let q := choose x.ram i x.regs[6] x.regs[2] x.regs[1]
  have post : Frame ReadByte (q.update x.ram) c.cpu.external := by
    refine (ret.frame.mono ?_).trans (vm.mem.mono fun _ hp => ReadByte.input hp)
    intro p hp
    apply SlotModel.SysRead.Secure.dispatch_records
    rcases hp with field | row
    · exact FsRun.TableBytes.records field
    exact ⟨by omega,by omega⟩
  exact seekUpdate (q := q) old (boundedChoice _ _ _ _ _) ((q.transfer pre).trans post)

theorem seekTables : SeekTables := @SeekAt.tables _

end Kernel.Proofs.Direct.ProcessFiles
