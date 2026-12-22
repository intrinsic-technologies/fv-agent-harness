import Harness.Spec.Channel.Wire

set_option autoImplicit false
namespace JobChannel.Harness

def resultMax := 16384
def argsMax := 65536
def itemMax := 8
def callCapacity := 4096
def idMax := 64
def chunkMax := 4096

inductive Pipe where
  | request
  | reply
  | command
  | result
  deriving DecidableEq, Repr

def Pipe.fd : Pipe → Nat
  | .request => 1
  | .reply => 0
  | .command => 3
  | .result => 2

def Pipe.writes : Pipe → Bool
  | .request | .command => true
  | _ => false

structure Frame where
  tag : UInt8
  body : Bytes
  deriving DecidableEq, Repr

def Frame.header (f : Frame) := f.tag :: le32 f.body.length
def Frame.bytes (f : Frame) := f.header ++ f.body

def Pipe.accepts : Pipe → UInt8 → Nat → Bool
  | .request, t, n => decide (t = 0x10 ∧ fits requestMax n)
  | .reply, t, n => decide ((t = 0x11 ∧ fits replyMax n) ∨ (t = 0x12 ∧ n = 0))
  | .command, t, n => decide (t < 7 ∧ fits argsMax n)
  | .result, t, n => decide ((t = 0x80 ∨ t = 0x81) ∧ n ≤ resultMax)

def Frame.ok (f : Frame) (dir : Pipe) := dir.accepts f.tag f.body.length = true

def Frame.request (b : Bytes) : Frame := ⟨0x10, b⟩
def Frame.reply (b : Bytes) : Frame := ⟨0x11, b⟩

inductive Parse where
  | partialFrame
  | invalid
  | got (f : Frame) (tail : Bytes)
  deriving DecidableEq, Repr

private def payload (dir : Pipe) (t : UInt8) (n : Nat) (rest : Bytes) : Parse :=
  if dir.accepts t n then
    if n ≤ rest.length then .got ⟨t, rest.take n⟩ (rest.drop n)
    else .partialFrame
  else .invalid

def parse (dir : Pipe) : Bytes → Parse
  | t :: a :: b :: c :: d :: rest => payload dir t (read32 a b c d) rest
  | _ => .partialFrame

theorem fits_in_header {dir : Pipe} {t : UInt8} {n : Nat} (h : dir.accepts t n = true) :
    n < 2^32 := by
  cases dir <;> simp only [Pipe.accepts] at h <;>
    have ht := of_decide_eq_true h <;>
    simp only [fits, requestMax, replyMax, argsMax, resultMax] at ht <;> omega

theorem parse_encoded {f : Frame} {dir : Pipe} (h : f.ok dir) (tail : Bytes) :
    parse dir (f.bytes ++ tail) = .got f tail := by
  rcases f with ⟨t,b⟩
  change dir.accepts t b.length = true at h
  simp [parse, payload, Frame.bytes, Frame.header, le32, le32_exact (fits_in_header h), h]

private theorem payload_exact {dir : Pipe} {t : UInt8} {n : Nat} {rest tail : Bytes} {f : Frame}
    (h : payload dir t n rest = .got f tail) :
    f.ok dir ∧ t :: (le32 n ++ rest) = f.bytes ++ tail := by
  unfold payload at h
  split at h <;> try contradiction
  rename_i valid
  split at h <;> try contradiction
  rename_i fits'
  cases h
  simp [Frame.bytes, Frame.header, Frame.ok, Nat.min_eq_left fits', valid]

theorem parse_exact {dir : Pipe} {raw tail : Bytes} {f : Frame}
    (h : parse dir raw = .got f tail) : f.ok dir ∧ raw = f.bytes ++ tail := by
  unfold parse at h
  split at h
  · have ok := payload_exact h
    rw [le32_read32] at ok
    exact ok
  · contradiction

theorem encoding_unique {dir : Pipe} {x y : Frame} {s t : Bytes}
    (hx : x.ok dir) (hy : y.ok dir) (e : x.bytes ++ s = y.bytes ++ t) :
    x = y ∧ s = t := by
  have h := parse_encoded hx s
  rw [e, parse_encoded hy] at h
  exact (Parse.got.inj h.symm)

end JobChannel.Harness
