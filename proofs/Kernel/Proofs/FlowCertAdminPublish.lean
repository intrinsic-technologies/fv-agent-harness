import Kernel.Proofs.DmaRunBurst
import Kernel.Proofs.FlowCertAdminBytes
import Kernel.Proofs.ServiceOpen

namespace Kernel.Proofs.Direct.NicAdmin
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {cfg : Ena.Config} {m : Ram} {h : Nat}

theorem wire_id (hh : h < 32) (cmd : ByteArray) : field (wire h cmd) 0 2 = h := by
  unfold wire
  rw [field,field,field,wire_get _ _ (i := 0) (count := 64) (by decide),
    wire_get _ _ (i := 1) (count := 64) (by decide)]
  change h % 256 + 256 * (0 + 256 * 0) = h
  omega

abbrev slot (h : Nat) := ringEntry enaAcqBase 32 64 h

theorem slot_range (h : Nat) :
    enaAcqBase ≤ slot h ∧ slot h + 64 ≤ enaAcqBase + 2048 := by
  have := Nat.mod_lt h (by decide : 0 < 32)
  unfold slot ringEntry
  omega

def rejected (i : Ena.Input) (code : Nat) : Bool :=
  code != 0 || i.badCommandId || i.badAdminFlags || i.badAdminPhase || i.adminExtended.toNat != 0

def publish (i : Ena.Input) (h id code : Nat) (s : Kernel.Proofs.Checked.Ena.Step cfg m) : Kernel.Proofs.Checked.Ena.Step cfg m :=
  let out := slot h
  let id' := (id + (if i.badCommandId then 1 else 0)) % 4096
  let t := if rejected i code then withCtrl s { s.nic.ctrl with failed := true } else s
  let t := putField (putField t out 2 id') (out + 2) 1 code
  let t := if i.adminExtended.toNat == 0 then t else putField t (out + 4) 2 i.adminExtended.toNat
  let owner := if i.badAdminPhase then 1 - phase h 32 else phase h 32
  let t := putField (putField t (out + 6) 2 0) (out + 3) 1
    (owner + if i.badAdminFlags then 2 else 0)
  { t with nic := { t.nic with adminHead := h + 1 } }

theorem acqStored (dma : cfg.dma = c6iMetalLayout.nicDma) (s : Kernel.Proofs.Checked.Ena.Step cfg m)
    {a n : Nat} (v : Nat) (lo : enaAcqBase ≤ a) (hi : a + n ≤ enaAcqBase + 2048) :
    DmaRun.Stored s (putField s a n v) .other ((List.range n).map (a + ·)) := by
  change 0x1602000 ≤ a at lo
  change a + n ≤ 0x1602800 at hi
  exact DmaRun.stored_field s v .other fun _ _ => DmaRun.target dma (.inl (by omega))

theorem publish_nic (dma : cfg.dma = c6iMetalLayout.nicDma) (i : Ena.Input)
    (h id code : Nat) (s : Kernel.Proofs.Checked.Ena.Step cfg m) :
    let d := if rejected i code then { s.nic with ctrl := { s.nic.ctrl with failed := true } }
             else s.nic
    (publish i h id code s).nic = { d with adminHead := h + 1 } := by
  obtain ⟨lo,hi⟩ := slot_range h
  have write (t : Kernel.Proofs.Checked.Ena.Step cfg m) {a n : Nat} (v : Nat) (l : slot h ≤ a)
      (r : a + n ≤ slot h + 64) : (putField t a n v).nic = t.nic :=
    (acqStored dma t v (by omega) (by omega)).nic
  have ext (t : Kernel.Proofs.Checked.Ena.Step cfg m) :
      (if i.adminExtended.toNat == 0 then t else
        putField t (slot h + 4) 2 i.adminExtended.toNat).nic = t.nic := by
    split
    · rfl
    · exact write _ _ (by omega) (by omega)
  have mark :
      (if rejected i code then withCtrl s { s.nic.ctrl with failed := true } else s).nic =
      (if rejected i code then { s.nic with ctrl := { s.nic.ctrl with failed := true } }
       else s.nic) := by split <;> rfl
  dsimp only [publish]
  rw [write _ (a := slot h+3) (n := 1) _ (by omega) (by omega),
      write _ (a := slot h+6) (n := 2) _ (by omega) (by omega),ext,
      write _ (a := slot h+2) (n := 1) _ (by omega) (by omega),
      write _ (a := slot h) (n := 2) _ (by omega) (by omega),mark]

end Kernel.Proofs.Direct.NicAdmin

namespace Kernel.Proofs.Direct.FlowCert
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout NicAdmin
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {cfg : Ena.Config} {m : Ram} {h : Nat} {cmd : ByteArray}

def completedDevice (d : Ena.Device) (i : Ena.Input) (next : Nat) : Ena.Device :=
  let after := if rejected i i.adminError.toNat then {d with ctrl := {d.ctrl with failed := true}}
    else d
  {after with adminHead := next}

theorem wireStepRead (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (head : s.nic.adminHead = h)
    (early : h < 11) (openAQ : s.nic.ctrl.wedged = false)
    (read : readBytes s.ram (ringEntry enaAqBase 32 64 h) 64 = some (wire h cmd)) :
    let t := putField s (slot h + 4) 60 0
    let result := if i.adminError != 0 then (t,i.adminError.toNat)
      else adminCommand t (wire h cmd) (slot h)
    adminOne i enaAqBase enaAcqBase 32 32 s = some (publish i h h result.2 result.1) := by
  have hh : h < 32 := by omega
  simp only [adminOne,openAQ,head,read,bind,Option.bind_some,wire_id hh,
    show decide (h ≥ 11) = false by simp [early],Bool.false_and,Bool.or_false]
  rfl

end Kernel.Proofs.Direct.FlowCert
