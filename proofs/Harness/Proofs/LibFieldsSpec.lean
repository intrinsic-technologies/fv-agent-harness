import Harness.Proofs.ProcessTransportCursorLibrary

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.LibFields
open Kernel.Spec.Guarantees (FirstUser)
open Kernel.Spec.Machine (gpr memLoad)
open _root_.Harness.Spec.Headline
open _root_.Harness.Spec.ServiceSlot (Word SlotCPU pcAt)
open _root_.Harness.Spec.ServiceSecurity (slotCpu streamAddr configAddr arenaAddr arenaSize)
open scoped JobChannel.Startup.Virtual

inductive Object where
  | stream
  | config
  | handshake (ptr : Word)

def Object.base : Object → Word
  | .stream => streamAddr
  | .config => configAddr
  | .handshake p => p

def Object.size : Object → Nat
  | .stream => 0x190
  | .config => 0xd0
  | .handshake _ => 0x528

def Object.tracked : Object → List Nat
  | .stream => [0, 0x18, 0x28, 0x30, 0x38, 0x40, 0x58, 0x60, 0x68, 0x78, 0x80, 0x88, 0x98, 0xa0,
      0xa8, 0xb0, 0xb8, 0xd0, 0xd8, 0xe8, 0xf0, 0xf8, 0x108, 0x110, 0x120, 0x138, 0x150,
      0x160, 0x178]
  | .config => [0x30, 0x68, 0xb8]
  | .handshake _ => [0x18, 0x358, 0x448]

def Object.writers : Object → Nat → List Nat
  | .stream, 0 => [0x1ebc2, 0x1ec8d]
  | .stream, 0x28 => [0x1ee29]
  | .stream, 0x30 => [0x1ee2d]
  | .stream, 0x38 => [0x1ee31]
  | .stream, 0x40 => [0x1ee25]
  | .stream, 0x58 => [0x222f4]
  | .stream, 0x60 => [0x1e944, 0x1ea33, 0x222f8]
  | .stream, 0x68 => [0x1e960, 0x1ea26]
  | .stream, 0x78 => [0x1e439, 0x1edad]
  | .stream, 0x88 => [0x23f32, 0x1edc9]
  | .stream, 0xa8 => [0x1ec23, 0x1ec90, 0x1f1d2]
  | .stream, 0xb0 => [0x1db83, 0x1dbd1, 0x1de4f, 0x1e0a3, 0x1eca5]
  | .stream, 0xb8 => [0x1db67, 0x1dbc3, 0x1e09c, 0x1ec9e]
  | .stream, 0xd0 => [0x1dba2, 0x1dbee, 0x1de7e, 0x1e0c0, 0x1ecba]
  | .stream, 0xd8 => [0x1e255, 0x1e2cc, 0x1ed1d]
  | .stream, 0xe8 => [0x1db6e, 0x1dbb5, 0x1dca1, 0x1dce7, 0x1dcf1, 0x1de85, 0x1e17f, 0x1ed32]
  | .stream, 0xf0 => [0x1d691, 0x1de0e, 0x1ed48]
  | .stream, 0xf8 => [0x1db10, 0x1dcf1, 0x1ed39]
  | .stream, 0x108 => [0x1e4ab, 0x1e4cc, 0x1e4d3, 0x1e4da, 0x1ed62, 0x1ed6b]
  | .stream, 0x110 => [0x1ec09, 0x1ec44, 0x1ec97, 0x1f1b1]
  | .stream, 0x120 => [0x1d72f, 0x1d9ff, 0x1e0df, 0x1ecc1]
  | .stream, 0x138 => [0x1d74c, 0x1d763, 0x1da20, 0x1da37, 0x1e0fc, 0x1ecdd]
  | .stream, 0x150 => [0x1d717, 0x1d9e9, 0x1ed80]
  | .stream, 0x160 => [0x1ef4d, 0x1ef84, 0x1efd4]
  | .config, 0x30 => [0x1ee17]
  | .config, 0xb8 => [0x1f039]
  | .handshake _, 0x18 => [0x1e789, 0x1e9c6]
  | .handshake _, 0x358 => [0x20eb1]
  | .handshake _, 0x448 => [0x1edf9, 0x23b96]
  | _, _ => []

def Object.current (s : SlotCPU) : Object → Prop
  | .handshake p => memLoad s.external (streamAddr + 0x68) 64 = p ∧
    arenaAddr.toNat ≤ p.toNat ∧ p.toNat + 0x528 ≤ arenaAddr.toNat + arenaSize
  | _ => True

def Object.writer (o : Object) (off : Nat) (s : SlotCPU) : Prop :=
  (∃ pc ∈ o.writers off, s.RIP = pcAt pc) ∨
    (s.RIP = pcAt 0x90 ∧ gpr s 0 = o.base ∧ (gpr s 2).toNat = o.size)

def Object.addr (o : Object) (off : Nat) : Word :=
  o.base + BitVec.ofNat 64 off

structure Interval (r : KernelRun) (k a b : Nat) : Prop where
  pin : ∃ ed, PinnedRun r ed
  lib : TlsLibraryContractAt r b
  first : FirstUser r.state k
  key : Main.bootKey r k ≠ none
  cov : r.Covered b
  lo : k ≤ a
  le : a ≤ b
  start : serviceUser r a = true
  stop : serviceUser r b = true

def Quiet (r : KernelRun) (a b : Nat) (o : Object) (off : Nat) : Prop :=
  ∀ j, a ≤ j → j < b → serviceUser r j = true →
    o.current (slotCpu r j) ∧ ¬ o.writer off (slotCpu r j)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.LibFields
