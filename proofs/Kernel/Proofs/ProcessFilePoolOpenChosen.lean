import Kernel.Proofs.ProcessFilePoolOpenInstall
import Kernel.Proofs.ProcessOutOpenSuccess

namespace Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe ForkTables
open SlotModel.FsRun.Pipe2.Pool (Used)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {m : Ram} {p : Fin 16} {d : Fin 32} {j : Nat} {x : View}
  {a : PlatformState} {q : Addr}

def Chosen (p : Fin 16) (d : Fin 32) (j : Nat) (q : Addr) : Prop :=
  Row (some j) q ∨ Cell p d q

theorem found {i n : Nat} (eq : firstUnused m i n = some j) :
    memLoad m (ofileAddr j) 32 = 0 := by
  induction n generalizing i with
  | zero => simp [firstUnused] at eq
  | succ n ih =>
    rw [firstUnused] at eq
    split at eq
    · rename_i zero
      obtain rfl := Option.some.inj eq
      exact zero
    exact ih eq

theorem freeRow (mt : Matches x (view a)) (selected : SlotModel.FsRun.Open.Mode.choice x = some j)
    (hj : j < 128) : FsRun.Create.refs a.cpu.external j = 0 := by
  have bound := ofileAddr_nat j hj
  have addr : openFileAddr FsRun.lm j = ofileAddr j := by
    apply BitVec.eq_of_toNat_eq
    rw [FsRun.file_nat hj,bound]
  have area : Inside Inputs (ofileAddr j) 4 :=
    ⟨by omega,by omega,fun _ _ _ => FsRun.Records.input ⟨by omega,by omega⟩⟩
  have eq := found (m := SlotModel.FsRun.Open.Mode.stack x) (i := 0) (n := 128) selected
  rw [(SlotModel.FsRun.Open.Mode.frame x).load_below (a := ofileAddr j) (k := 32) (by decide : 0x629300 ≤ 2^64)
    SlotModel.FsRun.Open.Mode.high (by omega)] at eq
  unfold FsRun.Create.refs
  rw [addr]
  exact (mt.mem.load (n := 32) area).trans eq

theorem freeCell (mt : Matches x (view a)) (free : slotNumber x.ram p d = 0) :
    memLoad a.cpu.external (fdAddr FsRun.lm p d) 16 = 0 := by
  rw [Linked.slotNumber_eq,FsRun.linked_slot] at free
  have := SlotModel.FsRun.Pipe2.fd_nat' p d
  have area : Inside Inputs (fdAddr FsRun.lm p d) 2 :=
    ⟨by omega,by omega,fun _ _ _ => FsRun.Records.input ⟨by omega,by omega⟩⟩
  exact (mt.mem.load (n := 16) area).trans (BitVec.eq_of_toNat_eq free)

theorem disjoint (mt : Matches x (view a)) (free : slotNumber x.ram p d = 0)
    (selected : SlotModel.FsRun.Open.Mode.choice x = some j)
    (used : Used a.cpu.external q) : ¬ Chosen p d j q := by
  have pd := p.isLt
  have dd := d.isLt
  rintro (⟨k,eq,win⟩ | win)
  · have sameKey : j = k := Option.some.inj eq
    subst k
    unfold Window at win
    rcases used with ⟨f,_,slot⟩ | ⟨r,busy,header⟩
    · unfold Window at slot
      omega
    unfold Window at header
    have same : r.val = j := by omega
    apply busy
    rw [same]
    exact freeRow mt selected (by omega)
  unfold Cell Window at win
  rcases used with ⟨f,busy,slot⟩ | ⟨r,_,header⟩
  · unfold Window at slot
    have caller : p = 1 := Fin.ext (show p.val = 1 by omega)
    have same : f = d := Fin.ext (by omega)
    subst p
    subst f
    exact busy (freeCell mt free)
  unfold Window at header
  omega

end Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool
